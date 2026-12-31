import LipidPanel.Cases
import LipidPanel.SingleDual

/-! # What one time series shows on its own

A single palmitate run needs no agreement on calibration across dates
or even between replicates. The two positive fits below may choose
different response factors.
-/

namespace LipidPanel
noncomputable section

namespace Alternative
def aOnlyG : Fin 10 → ℕ := columns
    [560568, 363441, 570984, 228074, 181097, 317175, 164074, 242351, 404493, 222124]

def aOnlyTrace : Trace where
  V :=
    [4154775492198, 8965527882999, 4807331071254, 24557672172180, 11549869435816,
      4724881194227]
  W :=
    [443414, 5422885, 2510340, 14972205, 17613093, 10777223]
  B :=
    [0, 2712698, 188611, 428055, 1397567, 53878]
  p :=
    [193116607, 16621190, 42724914, 40254807, 439391362, 114147033, 117902177, 148721578,
      26128000, 116409710]
  q :=
    [23943162, 550796, 11056960, 13045961, 79251973, 15452428, 35931294, 53450728, 5138076,
      37216043]
  z :=
    [[7120462, 1197810, 1010941, 7551406, 18966680, 5834384, 7627734, 5869748, 1427482, 3144604],
     [27983945, 0, 14181833, 46053192, 102962277, 21910907, 60057697, 70319994, 7574298,
      49098439],
     [0, 214805, 4557397, 40963181, 60204099, 0, 9677699, 550180, 5, 0],
     [15281399, 1500652, 0, 20423563, 43029044, 6132076, 13582277, 725902, 432083, 7364318],
     [30802214, 0, 18598843, 115221015, 154198239, 17976521, 70399430, 54494744, 5953811,
      30869690]]


def bOnlyG : Fin 10 → ℕ := columns
    [294398, 749509, 116810, 52628, 65126, 119985, 41752, 56323, 109037, 55956]

def bOnlyTrace : Trace where
  V :=
    [118540914923864, 123021867154610, 133933518446095, 69062312600352, 414286411727504,
      175685560459897]
  W :=
    [60799208, 97252762, 20989208, 57142355, 904125538, 1184220954]
  B :=
    [0, 4318978, 4834917, 3529745, 49787, 107434]
  p :=
    [147057334, 13299539, 38120542, 37161401, 367234848, 87922535, 110870313, 136507602,
      21725502, 107347596]
  q :=
    [9481002, 1655251, 2008123, 2916548, 24046879, 4240577, 8101832, 10284165, 1109724,
      8181966]
  z :=
    [[3936370, 0, 240429, 2158311, 11489585, 1835205, 3806121, 3449694, 446456, 2310039],
     [0, 314184, 583273, 3409548, 3184386, 884308, 1751325, 0, 169097, 1103252],
     [0, 7758, 30168, 5815405, 4952029, 225467, 1436292, 0, 48878, 0],
     [457548045, 49377499, 94273987, 488263282, 1600178731, 237100697, 505892204, 457204416,
      52365092, 404502769],
     [163635404, 0, 24021952, 262623295, 461354643, 80518975, 261599112, 99110074, 16888567,
      64475082]]



theorem a_test : aOnlyTrace.plan.test palmAInts aOnlyG id 5 4823 5177 = true := by
  decide +kernel

theorem b_test : bOnlyTrace.plan.test palmBInts bOnlyG id 5 299 326 = true := by
  decide +kernel

end Alternative

open LipidPanel.Alternative

/-- All 120 signals in the first palmitate series. -/
theorem first_palmitate :
    (∀ ε ≤ 0.05, ¬ ∃ a b, Fits 5 (factor ε) a b palmA) ∧
     ∃ a b, FlexFits 5 (factor 0.0354) a b palmA := by
  constructor
  · rintro ε he ⟨a, b, run⟩
    exact Dual.palm (run.weaken he (by norm_num)).reduced
  · exact ⟨_, fun _ => 1, realize (aOnlyTrace.plan.valid _ _ _ (by decide)
      (by norm_num [factor]) (by norm_num [factor]) a_test)⟩

/-- All 120 signals in the second series fit at 4.32 percent
when retention fractions may differ. -/
theorem second_palmitate : ∃ a b, FlexFits 5 (factor 0.0432) a b palmB :=
  ⟨_, fun _ => 1, realize (bOnlyTrace.plan.valid _ _ _ (by decide)
    (by norm_num [factor]) (by norm_num [factor]) b_test)⟩

theorem second_excludes (ε : ℝ) (he : ε ≤ 0.0433) :
    ¬ ∃ a b, Fits 5 (factor ε) a b palmB := by
  rintro ⟨a, b, run⟩
  exact Dual.palm_b (run.weaken he (by norm_num)).reduced

namespace Alternative
def aNineG : Fin 10 → ℕ := columns
    [245610, 1, 113299, 53331, 55135, 128334, 35313, 41920, 115603, 49415]

def aNineTrace : Trace where
  V :=
    [7584940096012, 15229144609053, 7827474185616, 39882612626328, 19829378788611,
      9573389114361]
  W :=
    [799177, 9043948, 1950005, 11516002, 107416612, 305611609]
  B :=
    [0, 9514332, 4192884, 6128370, 281144, 49787]
  p :=
    [139625993, 0, 31050775, 29255600, 321629209, 82379652, 88972680, 113851812, 19177168,
      85441235]
  q :=
    [7601650, 0, 1589818, 2210475, 17483930, 4549471, 5603755, 6699443, 1098970, 5940384]
  z :=
    [[900848, 0, 0, 987133, 1554513, 831127, 981423, 138899, 96029, 79950],
     [0, 0, 36876, 1621821, 90240, 0, 0, 0, 67063, 133958],
     [0, 0, 245100, 2430546, 4008837, 77992, 955269, 0, 5905, 0],
     [70564979, 0, 13116883, 66158559, 207343377, 43624675, 63332745, 52170358, 8843109,
      46141311],
     [479044635, 0, 96779623, 530793071, 1461277076, 280884240, 443578221, 329575200, 60965930,
      291897654]]


theorem a_nine_test :
    aNineTrace.plan.test palmAInts aNineG Contrast.omit 5 1939 2061 = true := by
  decide +kernel

end Alternative

/-- Removing the weakest PG channel still separates the two models
within the first palmitate series. -/
theorem first_nine :
    (∀ ε ≤ 0.032, ¬ ∃ a b, Fits 5 (factor ε) a b (Contrast.pullback Contrast.omit palmA)) ∧
     ∃ a b, FlexFits 5 (factor 0.0305) a b (Contrast.pullback Contrast.omit palmA) := by
  constructor
  · rintro ε he ⟨a, b, run⟩
    exact Dual.palm_nine (run.weaken he (by norm_num)).reduced
  · exact ⟨_, fun _ => 1, realize (aNineTrace.plan.valid _ _ _ (by decide)
      (by norm_num [factor]) (by norm_num [factor]) a_nine_test)⟩

end
end LipidPanel
