"""Check the palmitate model in Bokinsky & van den Berg, Figshare 27302661 v1.

Run with Python 3.9+ and the local .cps or .cps.gz file. This is a static
check of all reaction columns and the stored start. It uses exact decimal
input for the equations and verifies the binary64 agreement of the active
ACC parameters and the local constants printed in the file. It does not
simulate the model or establish any concentrations at the event.
"""

import argparse
import gzip
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from xml.etree import ElementTree as ET

SHA256 = "9f4c31be699e5dcf526e15d38f9293a6b55c3c6af99ce980291fe8e90fffe423"
MODEL = "CN=Root,Model=New Model"
VOLUME = MODEL + ",Vector=Compartments[compartment]"
DONORS = {
    "PlsB": ["16-ACP", "16u-ACP", "18-ACP", "18u-ACP", "16-CoA", "18u-CoA"],
    "PlsC": ["16-ACP", "16u-ACP", "18u-ACP", "20u-ACP", "16-CoA", "16u-CoA", "18u-CoA"],
}
B = {"PlsB-" + d for d in DONORS["PlsB"]}
C = {"PlsC-" + d for d in DONORS["PlsC"]}
L = {i + "LPA" for i in ("16", "16u", "18", "18u")}
P = {f"{i[:-3]}.{j}PA" for i in L for j in ("16", "16u", "18u", "20u")}
W = {p[:-2] + "PL" for p in P}
ACYL = {
    i + "-ACP"
    for i in (
        "4",
        "6",
        "8",
        "10",
        "12",
        "14",
        "16",
        "18",
        "10u",
        "12u",
        "14u",
        "16u",
        "18u",
        "20u",
    )
}
CARRIERS = ACYL | {"ACP", "malonyl-ACP"} | {d for d in B | C if d.endswith("-ACP")}
DYNAMIC = (
    B | C | L | P | W | ACYL | {"PlsB", "PlsC", "FabH", "FabB", "ACP", "malonyl-ACP"}
)
LONG = {"16-ACP", "16u-ACP", "18-ACP", "18u-ACP", "20u-ACP"}
# Exact concentrations in µM from the initial particle counts at 1 L.
NONZERO = {
    "FabH": Fraction(32118084053333329, 20073802533333333),
    "FabB": Fraction(301107038000000000, 60221407599999999),
    "ACP": Fraction(3011070380000000000, 60221407599999999),
    "acetyl-CoA": Fraction(36132844559999998000, 60221407599999999),
    "PlsB": Fraction(3011070380000000, 6691267511111111),
    "PlsC": Fraction(8010500342577362, 20073802533333333),
    "CdsA": Fraction(1338253502222222, 6691267511111111),
}
# Parameter names map to the active and local printed decimals, respectively.
ACC = {
    "vmax": ("100", "100"),
    "Kma": ("500", "500"),
    "Kmb": ("10", "10"),
    "Ki": ("4.9770300000000001", "4.97703"),
    "n": ("1.0046200000000001", "1.00462"),
}
FIXED = {
    "FabB Kma": "2.5",
    "FabB Kmb": "2.5",
    "FabB kcat": "10",
    "FabH Kma": "10",
    "FabH Kmb": "2",
    "FabH kcat": "5",
    "unsat_sat_flux_mod": "2.500870818826594",
    "PlsB koff": "100",
    "PlsC koff": "100",
    "CdsA Km": "10",
    "CdsA kcat": "10",
    "PlsB kon": "1000",
    "PlsC kon_unsat": "1004.6157902783951",
    "PlsB kcat": "9.9712864142891426",
    "PlsB Ki": "1199.8342492832924",
    "PlsC kcat": "10.053144842632417",
    "PlsC KmLPA": "0.14927944095789961",
    "growth rate": "0.00059999999999999995",
}
BI = "vmax*A*B/(Kma*Kmb + A*Kmb + B*Kma + A*B)"
FORMULAS = {
    "Function_37": BI,
    "Function_42": "(" + BI + ")*((Ki/(Ki+inhibitor))^n)",
    "Function_8": "V*substrate/(Km+substrate)",
    "Function_13": "k1*PRODUCT<substrate_i>",
    "Function_14": "k1*PRODUCT<substrate_i>-k2*PRODUCT<product_j>",
    "Function_43": "kcat*A*B/(Kma+ A)",
}


def require(ok: bool, label: str) -> None:
    """Keep checks enabled under Python optimization."""
    if not ok:
        raise ValueError(f"Unexpected {label}")


def species(name: str) -> str:
    """Return a metabolite's canonical name in the single compartment."""
    return f"{VOLUME},Vector=Metabolites[{name}]"


def value(name: str, ref: str = "Value") -> str:
    """Return an exact global quantity reference."""
    return f"<{MODEL},Vector=Values[{name}],Reference={ref}>"


def concentration(name: str) -> str:
    """Return an exact concentration reference."""
    return f"<{species(name)},Reference=Concentration>"


def check_state(
    model: ET.Element, items: dict[str, ET.Element], active: dict[str, ET.Element]
) -> None:
    """Check time, units, conserved totals and the fixed donor event."""
    for key, expected in {
        "timeUnit": "s",
        "quantityUnit": "µmol",
        "volumeUnit": "l",
        "type": "deterministic",
        "avogadroConstant": "6.0221407599999999e+23",
    }.items():
        require(model.get(key) == expected, key)
    (compartment,) = model.findall("ListOfCompartments/Compartment")
    require(compartment.get("name") == "compartment", "compartment")
    require(compartment.get("dimensionality") == "3", "volume dimension")
    keys = [x.attrib["objectReference"] for x in model.findall("StateTemplate/*")]
    values = model.findtext("InitialState", "").split()
    require(len(keys) == len(set(keys)) == len(values) == 142, "state template")
    require(
        set(keys)
        == {item.attrib["key"] for item in items.values()}
        | {model.attrib["key"], compartment.attrib["key"]},
        "state coverage",
    )
    state = dict(zip(keys, values))

    def initial(obj: ET.Element, cn: str, kind: str) -> Fraction:
        """Compare the active parameter set to the independent state vector."""
        row = active[cn]
        require(obj.get("simulationType") == row.get("simulationType") == kind, cn)
        require(
            obj.find("InitialExpression") is None
            and row.find("InitialExpression") is None,
            "initial expression " + cn,
        )
        number = Fraction(row.attrib["value"])
        require(number == Fraction(state[obj.attrib["key"]]), cn)
        return number

    require(initial(model, MODEL, "time") == 0, "time origin")
    require(initial(compartment, VOLUME, "fixed") == 1, "volume")
    for name, decimal in FIXED.items():
        cn = f"{MODEL},Vector=Values[{name}]"
        require(initial(items[name], cn, "fixed") == Fraction(decimal), name)
    scale = Fraction(model.attrib["avogadroConstant"]) / 10**6
    levels = {}
    fixed_species = {"acetyl-CoA", "16-CoA", "16u-CoA", "18u-CoA", "CdsA"}
    require(scale == 602214075999999990, "particles per µM")
    require(len(DYNAMIC) == 69, "reaction species count")
    for name in sorted(DYNAMIC | fixed_species):
        obj = items[name]
        require(
            obj.tag == "Metabolite"
            and obj.get("compartment") == compartment.get("key"),
            name,
        )
        require(obj.get("addNoise") == "false", name + " noise")
        kind = "reactions" if name in DYNAMIC else "fixed"
        levels[name] = initial(obj, species(name), kind) / scale
    require(
        {k: v for k, v in levels.items() if v} == NONZERO,
        "nonzero initial concentrations",
    )
    vmax = levels["CdsA"] * Fraction(FIXED["CdsA kcat"])
    require(vmax == Fraction(13382535022222220, 6691267511111111), "CdsA Vmax")

    (event,) = model.findall("ListOfEvents/Event")
    trigger = event.findtext("TriggerExpression", "").strip()
    require(trigger == f"<{MODEL},Reference=Time> GE 8000", "trigger")
    require(event.find("DelayExpression") is None, "event delay")
    require(
        event.get("fireAtInitialTime") == "0" and event.get("persistentTrigger") == "0",
        "event flags",
    )
    (action,) = event.findall("ListOfAssignments/Assignment")
    require(action.get("target") == species("16-CoA"), "event target")
    require(action.get("targetKey") == items["16-CoA"].get("key"), "target key")
    donor = Fraction(action.findtext("Expression", "").strip())
    require(donor == 5, "event value")
    require(donor * Fraction(FIXED["PlsB kon"]) == 5000, "PlsB association")
    require(
        donor * Fraction(FIXED["PlsC kon_unsat"]) / 20
        == Fraction("251.153947569598775"),
        "PlsC association",
    )


def check_task(root: ET.Element) -> None:
    """The stored deterministic time course starts at time zero with no steady-state solve."""
    (task,) = root.findall("ListOfTasks/Task[@type='timeCourse']")
    require(
        task.get("scheduled") == "false" and task.get("updateModel") == "false",
        "time course flags",
    )
    (method,) = task.findall("Method")
    require(method.get("type") == "Deterministic(LSODA)", "method")
    expected = {
        "AutomaticStepSize": "0",
        "StepNumber": "3000",
        "StepSize": "5",
        "Duration": "15000",
        "TimeSeriesRequested": "1",
        "OutputStartTime": "7990",
        "Output Event": "0",
        "Start in Steady State": "0",
        "Use Values": "0",
        "Values": "",
        "Integrate Reduced Model": "0",
        "Relative Tolerance": "9.9999999999999995e-07",
        "Absolute Tolerance": "9.9999999999999998e-13",
        "Max Internal Steps": "100000",
        "Max Internal Step Size": "0",
    }
    terms = list(task.iter("Parameter"))
    settings = {x.attrib["name"]: x.attrib["value"] for x in terms}
    require(
        len(settings) == len(terms) and settings == expected, "time course settings"
    )


def check_assignments(items: dict[str, ET.Element]) -> None:
    """Check assigned expressions literally, allowing reordering in sums."""

    def expression(name: str) -> str:
        """Read an assigned quantity."""
        require(items[name].get("simulationType") == "assignment", name)
        return items[name].findtext("Expression", "").strip()

    for name, pool in (
        ("longchain_ACP", LONG),
        ("total_LPA", L),
        ("total_PA", P),
        ("total_PL", W),
    ):
        require(
            sorted(expression(name).split("+")) == sorted(map(concentration, pool)),
            name,
        )
    losses = [f"<{MODEL},Vector=Reactions[{x} dilute],Reference=Flux>" for x in W]
    require(sorted(expression("PL flux").split("+")) == sorted(losses), "PL flux")
    base = value("FabB Vmax")
    for chain, factor in {
        "4": "0.33",
        "6": "0.86",
        "8": "0.97",
        "10": "0.97",
        "12": "",
        "14": "0.3",
        "16": "0.02",
        "16u": "0.15",
        "18u": "0.01",
    }.items():
        name = "FabB" + chain + "Vmax"
        require(expression(name) == base + ("*" + factor if factor else ""), name)
    turnover = value("PlsB kcat") + "*" + value("PlsB inhibition term")
    for name, expected in {
        "CdsA Vmax": concentration("CdsA") + "*" + value("CdsA kcat"),
        "FabH Vmax": concentration("FabH") + "*" + value("FabH kcat"),
        "FabB Vmax": value("FabB kcat") + "*" + concentration("FabB"),
        "FabB10uVmax": base + "*0.97*" + value("unsat_sat_flux_mod", "InitialValue"),
        "PlsC kcat_sat": value("PlsC kcat", "InitialValue") + "*1",
        "PlsB kcat-inhibition": turnover,
        "PlsB-kcat-inhibition-16u": turnover,
        "PlsB inhibition term": f"1/(1+{concentration('total_PL')}/{value('PlsB Ki', 'InitialValue')})",
        "PlsB-16uACP-kon": value("PlsB kon", "InitialValue") + "*0.05",
        "PlsC kon_sat": value("PlsC kon_unsat", "InitialValue") + "*0.05",
    }.items():
        require(expression(name) == expected, name)


def check_reactions(
    root: ET.Element,
    model: ET.Element,
    items: dict[str, ET.Element],
    active: dict[str, ET.Element],
) -> None:
    """Match all 93 columns and every rate source, including active assignments."""
    reactions = model.findall("ListOfReactions/Reaction")
    remaining = {r.attrib["name"]: r for r in reactions}
    require(len(remaining) == len(reactions) == 93, "reaction list")
    names = {obj.attrib["key"]: name for name, obj in items.items()}
    funcs = {f.attrib["key"]: f for f in root.findall("ListOfFunctions/Function")}
    for key, formula in FORMULAS.items():
        require(funcs[key].findtext("Expression", "").strip() == formula, key)
        reversible = "true" if key == "Function_14" else "false"
        require(funcs[key].get("reversible") == reversible, key + " direction")

    def side(r: ET.Element, tag: str) -> list[str]:
        """Read the multiset of substrates or products with unit stoichiometry."""
        result = []
        for term in r.iter(tag):
            require(term.get("stoichiometry") == "1", r.attrib["name"])
            result.append(names[term.attrib["metabolite"]])
        return sorted(result)

    for reaction in reactions:
        inputs = side(reaction, "Substrate")
        outputs = side(reaction, "Product")
        for pool in (B | {"PlsB"}, C | {"PlsC"}, CARRIERS, {"FabH"}, {"FabB"}):
            change = sum(x in pool for x in outputs) - sum(x in pool for x in inputs)
            require(change == 0, reaction.attrib["name"] + " conserved total")

    def column(
        name: str, inputs: list[str], outputs: list[str], key: str, **sources: str
    ) -> None:
        """Check exact species, parameter bindings and scaling of a rate."""
        r = remaining.pop(name)
        require(side(r, "Substrate") == sorted(inputs), name + " substrates")
        require(side(r, "Product") == sorted(outputs), name + " products")
        modifiers = ["longchain_ACP"] if name == "ACC_FabD" else []
        require(side(r, "Modifier") == modifiers, name + " modifiers")
        require(
            r.get("fast") == "false" and r.get("addNoise") == "false", name + " flags"
        )
        (law,) = r.findall("KineticLaw")
        require(law.get("function") == key, name + " law")
        require(law.get("scalingCompartment") == VOLUME, name + " scaling")
        require(law.get("unitType") == "Default", name + " units")
        require(r.get("reversible") == funcs[key].get("reversible"), name)
        args = {
            p.attrib["key"]: p.attrib["name"]
            for p in funcs[key].iter("ParameterDescription")
        }
        roles = {source: [source_name] for source, source_name in sources.items()}
        if key not in {"Function_37", "Function_42", "Function_43"}:
            roles["substrate"] = sorted(inputs)
        if key == "Function_14":
            roles["product"] = sorted(outputs)
        local = {k.attrib["name"]: k for k in r.iter("Constant")}
        if name == "ACC_FabD":
            require(local.keys() == ACC.keys(), "ACC_FabD constants")
        for call in law.iter("CallParameter"):
            param = args.pop(call.attrib["functionParameter"])
            cn = f"{MODEL},Vector=Reactions[{name}],ParameterGroup=Parameters,Parameter={param}"
            if name == "ACC_FabD" and param in ACC:
                (source,) = list(call)
                require(source.get("reference") == local[param].get("key"), cn)
                row = active[cn]
                require(
                    row.get("simulationType") == "fixed"
                    and row.find("InitialExpression") is None,
                    cn,
                )
                canonical, short = ACC[param]
                require(
                    Fraction(row.attrib["value"]) == Fraction(canonical), cn + " active"
                )
                require(
                    Fraction(local[param].attrib["value"]) == Fraction(short),
                    cn + " local",
                )
                require(float(canonical) == float(short), cn + " binary64")
                continue
            refs = sorted(names[x.attrib["reference"]] for x in call)
            require(refs == roles.pop(param), f"{name} parameter {param}")
            if param in sources and items[sources[param]].tag == "ModelValue":
                row = active[cn]
                require(row.get("simulationType") == "assignment", cn)
                expr = row.findtext("InitialExpression", "").strip()
                require(expr == value(sources[param], "InitialValue"), cn)
        require(not args and not roles, name + " parameter coverage")

    for enzyme, donors in DONORS.items():
        for donor in donors:
            bound = f"{enzyme}-{donor}"
            chain, carrier = donor.split("-")
            if enzyme == "PlsB":
                on = "PlsB-16uACP-kon" if donor == "16u-ACP" else "PlsB kon"
            else:
                on = "PlsC kon_sat" if chain == "16" else "PlsC kon_unsat"
            column(
                bound + " bind",
                [donor, enzyme],
                [bound],
                "Function_14",
                k1=on,
                k2=enzyme + " koff",
            )
            released = [enzyme, "ACP"] if carrier == "ACP" else [enzyme]
            if enzyme == "PlsB":
                rate = (
                    "PlsB-kcat-inhibition-16u"
                    if chain == "16u"
                    else "PlsB kcat-inhibition"
                )
                column(
                    bound + " react",
                    [bound],
                    released + [chain + "LPA"],
                    "Function_13",
                    k1=rate,
                )
            else:
                for lipid in sorted(L):
                    pa = f"{lipid[:-3]}.{chain}PA"
                    column(
                        f"{bound}+{lipid} react",
                        [bound, lipid],
                        released + [pa],
                        "Function_43",
                        A=lipid,
                        B=bound,
                        kcat="PlsC kcat",
                        Kma="PlsC KmLPA",
                    )
    for pa in sorted(P):
        pl = pa[:-2] + "PL"
        column(pa + " react", [pa], [pl], "Function_8", Km="CdsA Km", V="CdsA Vmax")
        column(pl + " dilute", [pl], [], "Function_13", k1="growth rate")
    require(len(remaining) == 14, "upstream column count")
    column(
        "ACC_FabD",
        ["acetyl-CoA", "ACP"],
        ["malonyl-ACP"],
        "Function_42",
        A="acetyl-CoA",
        B="ACP",
        inhibitor="longchain_ACP",
    )
    column(
        "FabH",
        ["acetyl-CoA", "malonyl-ACP"],
        ["4-ACP"],
        "Function_37",
        A="acetyl-CoA",
        B="malonyl-ACP",
        Kma="FabH Kma",
        Kmb="FabH Kmb",
        vmax="FabH Vmax",
    )
    # Reaction name prefix, input, product, and Vmax suffix. The 10u branch
    # consumes 10-ACP. The separate 10u-ACP coordinate stays at zero.
    for prefix, start, end, suffix in [
        ("4", "4", "6", "4"),
        ("6", "6", "8", "6"),
        ("8", "8", "10", "8"),
        ("10", "10", "12", "10"),
        ("12", "12", "14", "12"),
        ("14", "14", "16", "14"),
        ("16", "16", "18", "16"),
        ("10u", "10", "12u", "10u"),
        ("12u", "12u", "14u", "12"),
        ("14u", "14u", "16u", "14"),
        ("16u", "16u", "18u", "16u"),
        ("18u", "18u", "20u", "18u"),
    ]:
        donor = start + "-ACP"
        column(
            prefix + "FabB",
            [donor, "malonyl-ACP"],
            [end + "-ACP", "ACP"],
            "Function_37",
            A=donor,
            B="malonyl-ACP",
            Kma="FabB Kma",
            Kmb="FabB Kmb",
            vmax="FabB" + suffix + "Vmax",
        )
    require(not remaining, "reaction coverage")


def check_model(raw: bytes) -> None:
    """Inspect one COPASI document without running the model."""
    root = ET.fromstring(raw)
    for element in root.iter():
        element.tag = element.tag.rsplit("}", 1)[-1]
    require(
        [
            root.get(k)
            for k in (
                "versionMajor",
                "versionMinor",
                "versionDevel",
                "copasiSourcesModified",
            )
        ]
        == ["4", "39", "272", "0"],
        "COPASI version",
    )
    check_task(root)
    (model,) = root.findall("Model")
    metabolites = model.findall("ListOfMetabolites/*")
    objects = metabolites + model.findall("ListOfModelValues/*")
    items = {obj.attrib["name"]: obj for obj in objects}
    require(len(items) == len(objects), "duplicate names")
    require(
        sum(o.get("simulationType") == "reactions" for o in metabolites) == 69,
        "species count",
    )
    (sets,) = model.findall("ListOfModelParameterSets")
    (chosen,) = [row for row in sets if row.get("key") == sets.get("activeSet")]
    params = list(chosen.iter("ModelParameter"))
    active = {p.attrib["cn"]: p for p in params}
    require(len(active) == len(params) == 322, "parameter coverage")
    check_state(model, items, active)
    check_assignments(items)
    check_reactions(root, model, items, active)


def main() -> None:
    """Reject a different source before parsing its XML."""
    parser = argparse.ArgumentParser(
        description="Check Figshare file 49994505 (palmitate)"
    )
    parser.add_argument("file", type=Path, help="Local .cps or .cps.gz")
    args = parser.parse_args()
    raw = args.file.read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    require(sha256(raw).hexdigest() == SHA256, "SHA-256")
    check_model(raw)
    print(f"Matched SHA-256 {SHA256}")
    print(
        "Checked 69 reaction species, 93 columns, rates, units and conserved ACP and enzyme totals."
    )
    print(
        "Checked initial values and event. The time course starts at 0 s without a steady-state solve."
    )
    print(
        "Fixed 16-CoA jumps from 0 to 5 µM at 8000 s. Its association terms are 5000 and 251.153947569598775 /s."
    )
    print(
        "Active ACC Ki and n are 4.9770300000000001 and 1.0046200000000001. Local decimals match in binary64."
    )
    print("PL flux sums all 16 dilution rates. Gross synthesis sums 16 PA conversions.")


if __name__ == "__main__":
    main()
