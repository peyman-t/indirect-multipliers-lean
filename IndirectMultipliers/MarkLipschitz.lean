import IndirectMultipliers.AdaptiveBinary

/-! The exponential binary marking probability is β-Lipschitz on
nonnegative prices, as used to turn bounded price drift into probe-hazard
drift. -/

namespace IndirectMultipliers.MarkLipschitz

open IndirectMultipliers.AdaptiveBinary

private theorem markProb_sub_le (β q q' : ℝ)
    (hβ : 0 < β) (hq : 0 ≤ q) (hqq' : q ≤ q') :
    markProb β q' - markProb β q ≤ β * (q' - q) := by
  let d := q' - q
  have hd : 0 ≤ d := sub_nonneg.mpr hqq'
  have hβd : 0 ≤ β * d := mul_nonneg hβ.le hd
  have hexp : Real.exp (-β * q') =
      Real.exp (-β * q) * Real.exp (-β * d) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [d]
    ring
  have hfactor : Real.exp (-β * q) ≤ 1 := by
    have harg : -β * q ≤ 0 := by nlinarith [mul_nonneg hβ.le hq]
    simpa using (Real.exp_le_exp.mpr harg)
  have hgap_nonneg : 0 ≤ 1 - Real.exp (-β * d) := by
    have harg : -β * d ≤ 0 := by linarith
    have h := Real.exp_le_exp.mpr harg
    have h' : Real.exp (-β * d) ≤ 1 := by simpa using h
    linarith
  have hgap_le : 1 - Real.exp (-β * d) ≤ β * d := by
    have h := Real.add_one_le_exp (-β * d)
    linarith
  have hprod := mul_le_mul_of_nonneg_right hfactor hgap_nonneg
  have hidentity : markProb β q' - markProb β q =
      Real.exp (-β * q) * (1 - Real.exp (-β * d)) := by
    unfold markProb
    rw [hexp]
    ring
  calc
    markProb β q' - markProb β q =
        Real.exp (-β * q) * (1 - Real.exp (-β * d)) := hidentity
    _ ≤ 1 * (1 - Real.exp (-β * d)) := hprod
    _ ≤ β * d := by simpa using hgap_le
    _ = β * (q' - q) := rfl

theorem markProb_lipschitz (β q q' : ℝ)
    (hβ : 0 < β) (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    |markProb β q - markProb β q'| ≤ β * |q - q'| := by
  rcases le_total q q' with hqq' | hq'q
  · have hmono : markProb β q ≤ markProb β q' := by
      unfold markProb
      have harg : -β * q' ≤ -β * q := by
        nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hqq')]
      have h := Real.exp_le_exp.mpr harg
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hmono),
      abs_of_nonpos (sub_nonpos.mpr hqq')]
    have h := markProb_sub_le β q q' hβ hq hqq'
    nlinarith
  · have hmono : markProb β q' ≤ markProb β q := by
      unfold markProb
      have harg : -β * q ≤ -β * q' := by
        nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hq'q)]
      have h := Real.exp_le_exp.mpr harg
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hmono),
      abs_of_nonneg (sub_nonneg.mpr hq'q)]
    have h := markProb_sub_le β q' q hβ hq' hq'q
    nlinarith

theorem hazard_drift_of_price_drift (β q₀ qj v : ℝ) (j : ℕ)
    (hβ : 0 < β) (hq₀ : 0 ≤ q₀) (hqj : 0 ≤ qj)
    (hprice : |qj - q₀| ≤ v * (j : ℝ)) :
    |markProb β qj - markProb β q₀| ≤ β * v * (j : ℝ) := by
  calc
    |markProb β qj - markProb β q₀| ≤ β * |qj - q₀| :=
      markProb_lipschitz β qj q₀ hβ hqj hq₀
    _ ≤ β * (v * (j : ℝ)) :=
      mul_le_mul_of_nonneg_left hprice hβ.le
    _ = β * v * (j : ℝ) := by ring

end IndirectMultipliers.MarkLipschitz
