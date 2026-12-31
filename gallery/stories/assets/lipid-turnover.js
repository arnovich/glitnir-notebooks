(() => {
  const byId = id => document.getElementById(id);
  const arrival = byId("arrival");
  const error = byId("error");
  const limit = byId("limit");
  const percent = value => Number(value.toFixed(2)) + "%";

  // The normalized arrival density is 1 + d(1 − 2t). Its integral up to t
  // is mass, and integrating time against it gives moment. Half is retained.
  function share(t, d) {
    const mass = t + d * t * (1 - t);
    const moment = t * t / 2 + d * t * t * (0.5 - 2 * t / 3);
    return (0.5 + 0.2 * mass + 0.6 * moment) / (1 + mass);
  }

  function plot(kind, key, d) {
    const weight = kind === "weight";
    const points = [];
    let y;
    for (let i = 0; i <= 100; i += weight ? 100 : 1) {
      const t = i / 100;
      y = weight ? 86 - 70 * d * (1 - 2 * t) : 16 + 140 * (0.55 - share(t, d)) / 0.15;
      points.push((42 + 204 * t).toFixed(2) + "," + y.toFixed(3));
    }
    byId(kind + "-" + key).setAttribute("points", points.join(" "));
    byId(kind + "-dot-" + key).setAttribute("cy", y);

    // Keep both labels legible even when the two histories coincide.
    const centre = weight ? 86 : 16 + 140 / 3;
    const labelY = key === "pe" ? Math.max(y, centre + 10) : Math.min(y, centre - 10);
    const guide = byId(kind + "-guide-" + key);
    guide.setAttribute("y1", y);
    guide.setAttribute("y2", labelY);
    const label = byId(kind + "-label-" + key);
    label.setAttribute("y", labelY + 5);
    const value = weight ? Number((1 - d).toFixed(2)) : percent(50 - 5 * d);
    label.textContent = key.toUpperCase() + " " + value;
  }

  function redraw() {
    const early = Number(arrival.value);
    const d = (early - 50) / 25;
    byId("early").textContent = percent(early);
    byId("late").textContent = percent(100 - early);
    const timing = percent(early) + " of new PE and " + percent(100 - early) +
      " of new PG at the endpoint arrived in the first half.";
    arrival.setAttribute("aria-valuetext", timing);
    byId("weight-desc").textContent = timing;
    for (const key of ["pe", "pg"]) {
      const shift = key === "pe" ? d : -d;
      plot("weight", key, shift);
      plot("response", key, shift);
      byId("time-" + key).textContent = percent(50 + 25 * shift);
      byId("new-" + key).textContent = percent(50 - 10 * shift);
      byId("final-" + key).textContent = percent(50 - 5 * shift);
    }
    byId("response-desc").textContent = "The share starts at 50% in both classes and ends at " +
      percent(50 - 5 * d) + " in PE and " + percent(50 + 5 * d) + " in PG.";
    byId("match").textContent = d === 0 ? "Restore example" : "Match timing";
    const difference = Number((10 * d).toFixed(2));
    byId("gap").textContent = d === 0 ? "Both end at 50%." :
      "Final difference of " + difference + (difference === 1 ? " percentage point." : " percentage points.");
  }

  // C₂/C₂₀ from Figure 3.xlsx, palmitate PL, rows 7 and 11, (AE/AC)/(AQ/AO).
  // Compare fourth powers to preserve the strict inequality without rounding.
  const numerator = 890954847349468970734752189255830207456667288014501071893960000000n;
  const denominator = 251326966453402750481448656540605889994509350018701837935639799997n;

  function canFit(basisPoints, hundredths) {
    const e = BigInt(basisPoints);
    const l = BigInt(hundredths);
    const top = (10000n + e) * (l * l + 10000n);
    const bottom = (10000n - e) * 200n * l;
    return top ** 4n * denominator > bottom ** 4n * numerator;
  }

  function recalculate() {
    const basisPoints = Math.round(100 * Number(error.value));
    const hundredths = Math.round(100 * Number(limit.value));
    const allowance = (basisPoints / 100).toFixed(2) + "%";
    const ceiling = (hundredths / 100).toFixed(2) + "×";
    byId("error-value").textContent = allowance;
    byId("limit-value").textContent = ceiling;
    error.setAttribute("aria-valuetext", allowance);
    limit.setAttribute("aria-valuetext", ceiling + " for each limit");

    const compatible = canFit(basisPoints, hundredths);
    const outcome = byId("outcome");
    const verdict = compatible ? "Compatible" : "Excluded";
    if (outcome.textContent === verdict) return;
    outcome.classList.toggle("excluded", !compatible);
    outcome.textContent = verdict;
    byId("decision").textContent = compatible ?
      "Some history and calibration fit all six samples within both limits." :
      "No history and calibration fit all six samples within both limits.";
  }

  arrival.addEventListener("input", redraw);
  byId("match").addEventListener("click", () => {
    arrival.value = Number(arrival.value) === 50 ? 62.5 : 50;
    redraw();
  });
  for (const field of [error, limit]) {
    field.addEventListener("input", recalculate);
    byId(field.id + "-minus").addEventListener("click", () => {
      field.stepDown();
      recalculate();
    });
    byId(field.id + "-plus").addEventListener("click", () => {
      field.stepUp();
      recalculate();
    });
  }

  // Print the original timing example that the surrounding text describes.
  let saved;
  window.addEventListener("beforeprint", () => {
    if (saved !== undefined) return;
    saved = arrival.value;
    arrival.value = arrival.defaultValue;
    redraw();
  });
  window.addEventListener("afterprint", () => {
    if (saved === undefined) return;
    arrival.value = saved;
    saved = undefined;
    redraw();
  });

  redraw();
  recalculate();
  document.querySelectorAll(".lipid-controls").forEach(group => { group.hidden = false; });
})();
