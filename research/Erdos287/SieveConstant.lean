import Mathlib

/-!
# Constant in the sixth-root lower sieve for Erdős 287

The odd-prime local density is 1/(p-1). Its correction to the Mertens
product is bounded below using exact rational arithmetic up to 100
and a telescoping lower bound beyond 100.
-/

open Finset

namespace Erdos287Sieve

def localFactor (p : ℕ) : ℚ :=
  if 2 < p ∧ p.Prime then 1 - 1 / ((p:ℚ)-1)^2 else 1

def correction (z : ℕ) : ℚ := ∏ p ∈ range (z+1), localFactor p

theorem correction_eq (z : ℕ) :
    correction z = ∏ p ∈ (range (z+1)).filter (fun p => 2 < p ∧ p.Prime),
      (1 - 1/((p:ℚ)-1)^2) := by
  simp only [correction, localFactor, prod_filter]

/-- Exact factorization of the main term at every finite cutoff. -/
theorem local_density_product (z : ℕ) :
    let P := (range (z+1)).filter (fun p => 2 < p ∧ p.Prime)
    (∏ p ∈ P, (1 - 1/((p:ℚ)-1))) =
      (∏ p ∈ P, (1 - 1/(p:ℚ))) * correction z := by
  dsimp only
  rw [correction_eq, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h : (2:ℚ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
  field_simp [show (p:ℚ) ≠ 0 by linarith, show (p:ℚ)-1 ≠ 0 by linarith]
  ring

private def prefixProduct : ℕ → ℚ
  | 0 => localFactor 0
  | n+1 => prefixProduct n * localFactor (n+1)

private lemma correction_eq_prefixProduct (z : ℕ) : correction z = prefixProduct z := by
  induction z with
  | zero => simp [correction, prefixProduct]
  | succ n ih =>
    change (∏ p ∈ range ((n+1)+1), localFactor p) = prefixProduct n * localFactor (n+1)
    rw [prod_range_succ]
    exact congrArg (· * localFactor (n+1)) ih

private lemma base_certificate : (327:ℚ)/500 * 100 / 99 ≤ correction 100 := by
  rw [correction_eq_prefixProduct]
  decide +kernel

/-- The product over all integers from 101 to z telescopes.
Keeping only the prime factors can only increase it. -/
theorem correction_lower_aux (z : ℕ) (hz : 100 ≤ z) :
    (327:ℚ)/500 * z / (z-1 : ℚ) ≤ correction z := by
  induction z, hz using Nat.le_induction with
  | base => convert base_certificate using 1; norm_num
  | succ n hn ih =>
    have hn' : (100:ℚ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n:ℚ) := by linarith
    have hn1 : 0 < (n:ℚ)-1 := by linarith
    have hfac : 1 - 1/(n:ℚ)^2 ≤ localFactor (n+1) := by
      unfold localFactor
      split_ifs <;> push_cast <;> simp
    have hpos : 0 ≤ 1 - 1/(n:ℚ)^2 := by
      have hs : 1 ≤ (n:ℚ)^2 := by nlinarith
      have := (div_le_one (sq_pos_of_pos hn0)).2 hs
      linarith
    have hzero : 0 ≤ correction n := le_trans (by positivity) ih
    change _ ≤ ∏ p ∈ range ((n+1)+1), localFactor p
    rw [prod_range_succ]
    change _ ≤ correction n * localFactor (n+1)
    calc
      _ = ((327:ℚ)/500 * n / (n-1:ℚ)) * (1 - 1/(n:ℚ)^2) := by
        push_cast
        field_simp [hn0.ne', hn1.ne']
        ring
      _ ≤ _ := mul_le_mul ih hfac hpos hzero

theorem correction_lower (z : ℕ) (hz : 100 ≤ z) :
    (327:ℚ)/500 ≤ correction z := by
  have h : (100:ℚ) ≤ z := by exact_mod_cast hz
  refine le_trans ?_ (correction_lower_aux z hz)
  apply (le_div_iff₀ (by linarith)).2
  linarith

private theorem log_lower : (331:ℝ)/500 < Real.log (97/50:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (100/97:ℝ) by norm_num)
  have eqn : Real.log (97/50:ℝ) = Real.log 2 - Real.log (100/97:ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [eqn]
  linarith only [h, Real.log_two_gt_d9]

/-- The dimension-one lower-sieve coefficient at s = 6*(49/100)
exceeds 44/25, leaving 1/100 above the required 7/4. -/
theorem coefficient_margin (z : ℕ) (hz : 100 ≤ z) :
    (44:ℝ)/25 < 12*(correction z : ℝ)*Real.log (97/50:ℝ)/(147/50:ℝ) := by
  have hc' : (((327:ℚ)/500:ℚ):ℝ) ≤ (correction z : ℝ) :=
    Rat.cast_le.mpr (correction_lower z hz)
  have hc : (327:ℝ)/500 ≤ (correction z : ℝ) := by norm_num at hc' ⊢; exact hc'
  have hg := mul_le_mul_of_nonneg_right hc (le_of_lt (lt_trans (by norm_num) log_lower))
  have hlog := mul_lt_mul_of_pos_left log_lower (by norm_num : (0:ℝ) < 327/500)
  linarith

end Erdos287Sieve

#print axioms Erdos287Sieve.local_density_product
#print axioms Erdos287Sieve.coefficient_margin
