import Mathlib

/-! The diagonal r = s in the large-prime-factor count of Erdős 287. -/

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace Erdos287Diagonal

def diagonal (N : ℕ) : Finset ℕ :=
  (Icc ((N+2)/2) N).filter fun q => q.Prime ∧
    ∃ r : ℕ, r.Prime ∧ 2*N < r^3 ∧ 2*q-1 = r*r

theorem diagonal_card (N : ℕ) : (diagonal N).card ≤ Nat.sqrt (2*N) := by
  let roots := Icc 1 (Nat.sqrt (2*N))
  have hsub : diagonal N ⊆ roots.image (fun r : ℕ => (r*r+1)/2) := by
    intro q hq
    obtain ⟨hqI, hqp, r, hr, _, heq⟩ := mem_filter.mp hq
    obtain ⟨_, hqN⟩ := mem_Icc.mp hqI
    have hq1 := hqp.pos
    have hle : r*r ≤ 2*N := by omega
    have hr1 := hr.pos
    exact mem_image.mpr ⟨r, mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr hle⟩, by omega⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp [roots]))

/-- The diagonal is negligible on the scale N/log²N. -/
theorem diagonal_normalized :
    Tendsto (fun N : ℕ => ((diagonal N).card : ℝ) * (Real.log N)^2 / N)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => (Real.log n)^2 / Real.sqrt n) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr
    intro n
    change (Real.log (n : ℝ)) ^ (2 : ℝ) / (n : ℝ) ^ (1/2 : ℝ) = _
    rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
  have h0 : Tendsto (fun n : ℕ => 2 * ((Real.log n)^2 / Real.sqrt n)) atTop (𝓝 0) := by
    simpa using hlog.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsq : ((Nat.sqrt (2*n) : ℕ) : ℝ)^2 ≤ 2*(n:ℝ) := by
      exact_mod_cast Nat.sqrt_le' (2*n)
    have hbound : (Nat.sqrt (2*n) : ℝ) ≤ 2*Real.sqrt n := by
      by_contra! h
      have hsqgt := mul_self_lt_mul_self (by positivity : 0 ≤ 2*Real.sqrt (n:ℝ)) h
      nlinarith [Real.sq_sqrt hn0.le]
    have hcard : ((diagonal n).card : ℝ) ≤ 2*Real.sqrt n :=
      (show ((diagonal n).card : ℝ) ≤ Nat.sqrt (2*n) by exact_mod_cast diagonal_card n).trans hbound
    calc
      _ ≤ (2*Real.sqrt n) * (Real.log n)^2 / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)) hn0.le
      _ = _ := by
        have hs := (Real.sqrt_pos.mpr hn0).ne'
        have hs2 : (n:ℝ) = Real.sqrt n * Real.sqrt n := by
          rw [Real.mul_self_sqrt hn0.le]
        calc
          _ = (2*Real.sqrt n) * (Real.log n)^2 / (Real.sqrt n * Real.sqrt n) :=
            congrArg (fun d : ℝ => (2*Real.sqrt n) * (Real.log n)^2 / d) hs2
          _ = _ := by field_simp [hs]

end Erdos287Diagonal

#print axioms Erdos287Diagonal.diagonal_card
#print axioms Erdos287Diagonal.diagonal_normalized

end
