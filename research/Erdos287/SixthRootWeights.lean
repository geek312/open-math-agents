import Mathlib
import Submission.ChenTheorem.Lemma9.LinearSieve.CalibratedRosserBounds
import Submission.ChenTheorem.Analysis.MertensProduct
import Submission.ChenTheorem.Analysis.PrimeNumberTheorem
import Submission.ChenTheorem.Lemma9.LinearSieve.PrimeSequence
import Submission.ChenTheorem.Lemma9.LinearSieve.SieveProduct

/-!
# Sixth-root lower weights for the prime variant of Erdős 287

The target reproduces H1 of upstream PR 131156. The external dependency
is lixiang90/chen_theorem, commit 947f7990ef9b9a0f1bd021f5ed489020d42e0d5b.
Only the specialization and transfers are included here. The finite Rosser
construction and the calibrated lower bound are imported from that project.
-/


/-!
Finite lower Rosser weights for the sixth-root branch of Erdős 287.
Uses declarations from lixiang90/chen_theorem at
947f7990ef9b9a0f1bd021f5ed489020d42e0d5b (LeanEval port).
External proofs remain in their source package. This file supplies only the
finite specialization and the elementary helper theorems used by it.
-/

open Finset
open scoped BigOperators Classical

namespace Erdos287Sieve

/-- Odd primes at the inclusive sixth-root cutoff, recorded without real powers. -/
def sixthRootPrimes (N : ℕ) : Finset ℕ :=
  (range (2 * N + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ p ^ 6 ≤ 2 * N)

theorem mem_sixthRootPrimes (N p : ℕ) :
    p ∈ sixthRootPrimes N ↔ p.Prime ∧ 2 < p ∧ p ^ 6 ≤ 2 * N := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    have hp := (Nat.le_self_pow (by decide : (6 : ℕ) ≠ 0) p).trans h.2.2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩

/-- Identify the primorial's prime set with the usual odd primes up to any
integer cutoff representing the sixth-power test. -/
theorem sixthRootPrimes_eq (N z : ℕ)
    (hz : ∀ p : ℕ, p ^ 6 ≤ 2 * N ↔ p ≤ z) :
    sixthRootPrimes N = z.primesLE.filter (fun p : ℕ => 2 < p) := by
  ext p
  rw [mem_sixthRootPrimes, mem_filter, Nat.mem_primesLE, hz p]
  tauto

def sixthRootPrimorial (N : ℕ) : ℕ := ∏ p ∈ sixthRootPrimes N, p

theorem sixthRootPrimorial_ne_zero (N : ℕ) : sixthRootPrimorial N ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => ((mem_sixthRootPrimes N p).mp hp).1.ne_zero

/-- On odd inputs, coprimality with the odd primorial is exactly sixth-root roughness. -/
theorem gcd_eq_one_iff_sixthRootRough (N m : ℕ) (hm : m % 2 = 1) :
    m.gcd (sixthRootPrimorial N) = 1 ↔
      ∀ r : ℕ, r.Prime → r ^ 6 ≤ 2 * N → ¬ r ∣ m := by
  change m.Coprime (∏ p ∈ sixthRootPrimes N, p) ↔ _
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h r hr hrpow
    by_cases hodd : 2 < r
    · exact hr.coprime_iff_not_dvd.mp
        (h r ((mem_sixthRootPrimes N r).mpr ⟨hr, hodd, hrpow⟩)).symm
    · have hr2 : r = 2 := by have := hr.two_le; omega
      subst r
      omega
  · intro h r hr
    obtain ⟨hprime, _, hpow⟩ := (mem_sixthRootPrimes N r).mp hr
    exact (hprime.coprime_iff_not_dvd.mpr (h r hprime hpow)).symm

private theorem sum_eq_of_mem_iff_on_support (A B : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ d, f d ≠ 0 → (d ∈ A ↔ d ∈ B)) :
    ∑ d ∈ A, f d = ∑ d ∈ B, f d := by
  calc
    _ = ∑ d ∈ A ∩ B, f d := by
      symm
      apply sum_subset (fun _ hd => (mem_inter.mp hd).1)
      intro d hd hnot
      by_contra hn
      exact hnot (mem_inter.mpr ⟨hd, (h d hn).mp hd⟩)
    _ = _ := by
      apply sum_subset (fun _ hd => (mem_inter.mp hd).2)
      intro d hd hnot
      by_contra hn
      exact hnot (mem_inter.mpr ⟨(h d hn).mpr hd, hd⟩)

/-- Reindex the restricted divisor sum at an arbitrary input by divisors of its gcd. -/
theorem sum_dvd_eq_gcd_divisors (D : Finset ℕ) (K m : ℕ) (hK : K ≠ 0) (w : ℕ → ℝ)
    (hsupp : ∀ d, w d ≠ 0 → d ∈ D ∧ d ∣ K) :
    (∑ d ∈ D, if d ∣ m then w d else 0) = ∑ d ∈ (m.gcd K).divisors, w d := by
  have hg : m.gcd K ≠ 0 := by
    intro h
    apply hK
    simpa [h] using Nat.gcd_dvd_right m K
  rw [← sum_filter]
  apply sum_eq_of_mem_iff_on_support
  intro d hn
  obtain ⟨hd, hdK⟩ := hsupp d hn
  constructor
  · intro h
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (mem_filter.mp h).2 hdK, hg⟩
  · intro h
    exact mem_filter.mpr ⟨hd, (Nat.mem_divisors.mp h).1.trans (Nat.gcd_dvd_left m K)⟩

/-- The finite model identity for any test function, including the totient density. -/
theorem sum_model_eq_primorial_divisors (D : Finset ℕ) (K : ℕ) (hK : K ≠ 0)
    (w a : ℕ → ℝ) (hsupp : ∀ d, w d ≠ 0 → d ∈ D ∧ d ∣ K) :
    ∑ d ∈ D, w d * a d = ∑ d ∈ K.divisors, w d * a d := by
  apply sum_eq_of_mem_iff_on_support
  intro d hn
  have hw : w d ≠ 0 := fun hz => hn (by simp [hz])
  obtain ⟨hd, hdK⟩ := hsupp d hw
  exact ⟨fun _ => Nat.mem_divisors.mpr ⟨hdK, hK⟩, fun _ => hd⟩

/-- The Rosser lower Möbius condition restricted to divisors of the primorial
implies the precise pointwise indicator bound used by reduction 131156. -/
theorem sixthRoot_pointwise_minorant (N : ℕ) (w : ℕ → ℝ)
    (hsupp : ∀ d, w d ≠ 0 →
      d ∈ (Icc 1 (2 * N)).filter (fun d : ℕ => Odd d ∧ d ^ 100 ≤ (2 * N) ^ 49) ∧
      d ∣ sixthRootPrimorial N)
    (hlower : ∀ n : ℕ, n ∣ sixthRootPrimorial N →
      (∑ d ∈ n.divisors, w d) ≤ if n = 1 then (1 : ℝ) else 0)
    (m : ℕ) (hm : m % 2 = 1) :
    (∑ d ∈ (Icc 1 (2 * N)).filter (fun d : ℕ => Odd d ∧ d ^ 100 ≤ (2 * N) ^ 49),
      if d ∣ m then w d else 0) ≤
      if ∀ r : ℕ, r.Prime → r ^ 6 ≤ 2 * N → ¬ r ∣ m then (1 : ℝ) else 0 := by
  rw [sum_dvd_eq_gcd_divisors _ _ _ (sixthRootPrimorial_ne_zero N) _ hsupp,
    ← gcd_eq_one_iff_sixthRootRough N m hm]
  have h := hlower (m.gcd (sixthRootPrimorial N)) (Nat.gcd_dvd_right _ _)
  by_cases hh : m.gcd (sixthRootPrimorial N) = 1 <;> simpa [hh] using h

end Erdos287Sieve




open Finset
open scoped BigOperators Classical

namespace Erdos287Sieve

/-- Convert the strict real cutoff on Rosser coefficients into the inclusive
integer power test defining the admissible moduli. -/
theorem mem_level_of_strict_real_cutoff {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (hodd : Odd d) (hlev : (d : ℝ) < ((2 * N : ℕ) : ℝ) ^ (49 / 100 : ℝ)) :
    d ∈ (Icc 1 (2 * N)).filter (fun k : ℕ => Odd k ∧ k ^ 100 ≤ (2 * N) ^ 49) := by
  have hbase : 0 ≤ ((2 * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpowReal : (d : ℝ) ^ (100 : ℕ) ≤ ((2 * N : ℕ) : ℝ) ^ (49 : ℕ) := calc
    _ ≤ (((2 * N : ℕ) : ℝ) ^ (49 / 100 : ℝ)) ^ (100 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hlev.le _
    _ = _ := by
      rw [← Real.rpow_mul_natCast hbase]
      norm_num
  have hpow : d ^ 100 ≤ (2 * N) ^ 49 := by exact_mod_cast hpowReal
  have hlarge : (2 * N) ^ 49 ≤ (2 * N) ^ 100 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have htop : d ≤ 2 * N :=
    (Nat.pow_le_pow_iff_left (by decide : (100 : ℕ) ≠ 0)).mp (hpow.trans hlarge)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, htop⟩, hodd, hpow⟩

/-- All divisors of a product of odd primes are positive and odd. -/
theorem pos_and_odd_of_odd_prime_product_dvd (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) {d : ℕ} (hd : d ∣ ∏ p ∈ P, p) :
    0 < d ∧ Odd d := by
  have hprod : (∏ p ∈ P, p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hdpos : 0 < d := by
    by_contra! h
    have hzero : d = 0 := by omega
    exact hprod (by simpa [hzero] using hd)
  have hcop : Nat.Coprime 2 (∏ p ∈ P, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hprime, hgt⟩ := hP p hp
    exact Nat.coprime_two_left.mpr (hprime.odd_iff.mpr hgt)
  refine ⟨hdpos, Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr ?_)⟩
  intro htwo
  exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop) (htwo.trans hd)

/-- A strict-level coefficient supported on a divisor of the odd primorial
automatically belongs to the PR's exact integer moduli set. -/
theorem mem_level_of_prime_product_dvd (N d : ℕ) (hN : 0 < N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) (hd : d ∣ ∏ p ∈ P, p)
    (hlev : (d : ℝ) < ((2 * N : ℕ) : ℝ) ^ (49 / 100 : ℝ)) :
    d ∈ (Icc 1 (2 * N)).filter (fun k : ℕ => Odd k ∧ k ^ 100 ≤ (2 * N) ^ 49) := by
  obtain ⟨hpos, hodd⟩ := pos_and_odd_of_odd_prime_product_dvd P hP hd
  exact mem_level_of_strict_real_cutoff hN hpos hodd hlev

end Erdos287Sieve




open Finset
open scoped BigOperators Classical

namespace Erdos287Sieve

/-- Take the natural floor only after the real sixth root. This preserves the
boundary when the argument is a perfect sixth power. -/
theorem sixthPow_le_iff_le_floor_root (p x : ℕ) :
    p ^ 6 ≤ x ↔ p ≤ ⌊(x : ℝ) ^ (1 / 6 : ℝ)⌋₊ := by
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [Nat.le_floor_iff (Real.rpow_nonneg hx _)]
  constructor
  · intro h
    have hr : (p : ℝ) ^ (6 : ℕ) ≤ (x : ℝ) := by exact_mod_cast h
    have hroot := Real.rpow_le_rpow (pow_nonneg hp 6) hr (by norm_num : (0 : ℝ) ≤ 1/6)
    rw [← Real.rpow_natCast (p : ℝ) 6, ← Real.rpow_mul hp] at hroot
    norm_num at hroot
    exact hroot
  · intro h
    have hr := pow_le_pow_left₀ hp h (6 : ℕ)
    rw [← Real.rpow_mul_natCast hx] at hr
    norm_num at hr
    exact_mod_cast hr

/-- The external Rosser sieve's odd-prime set at the rounded sixth root
coincides with the integer sixth-power cutoff used by the reduction. -/
theorem sixthRoot_primes_eq_floor_primes (N : ℕ) :
    (range (2 * N + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ p ^ 6 ≤ 2 * N) =
      (⌊((2 * N : ℕ) : ℝ) ^ (1/6 : ℝ)⌋₊).primesLE.filter (fun p : ℕ => 2 < p) := by
  ext p
  simp only [mem_filter, mem_range, Nat.mem_primesLE]
  constructor
  · rintro ⟨_, hprime, hgt, hpow⟩
    exact ⟨⟨(sixthPow_le_iff_le_floor_root p (2 * N)).mp hpow, hprime⟩, hgt⟩
  · rintro ⟨⟨hfloor, hprime⟩, hgt⟩
    have hpow := (sixthPow_le_iff_le_floor_root p (2 * N)).mpr hfloor
    have hp := (Nat.le_self_pow (by decide : (6 : ℕ) ≠ 0) p).trans hpow
    exact ⟨by omega, hprime, hgt, hpow⟩

end Erdos287Sieve




open Finset Chen.LinearSieve
open scoped BigOperators Classical

namespace Erdos287Sieve

/-- Nonzero Rosser coefficients are supported on divisors of the sifting product. -/
theorem rosser_dvd_of_ne_zero (P : Finset ℕ) (z : ℕ) (b : Bool) (L : ℝ) (d : ℕ)
    (h : rosserCoefficient P z b L d ≠ 0) : d ∣ ∏ p ∈ P, p := by
  by_contra hd
  apply h
  unfold rosserCoefficient
  rw [dif_neg]
  rintro ⟨ps, hps, rfl⟩
  exact hd (rosserTerms_prod_dvd P z b L hps)

/-- The concrete lower Rosser weights at the sixth-root cutoff give both finite
minorant conditions and the exact, unapproximated model polynomial. -/
theorem rosser_sixthRoot_finite (N : ℕ) (hN : 0 < N) (Q : ℝ) :
    let P := sixthRootPrimes N
    let z := ⌊((2 * N : ℕ) : ℝ) ^ (1/6 : ℝ)⌋₊ + 1
    let L := ((2 * N : ℕ) : ℝ) ^ (49/100 : ℝ)
    let S := (Icc 1 (2*N)).filter (fun d : ℕ => Odd d ∧ d ^ 100 ≤ (2*N) ^ 49)
    let w := rosserCoefficient P z false L
    (∀ d ∈ S, |w d| ≤ 1) ∧
    (∀ m : ℕ, m % 2 = 1 →
      (∑ d ∈ S, if d ∣ m then w d else 0) ≤
        if ∀ r : ℕ, r.Prime → r^6 ≤ 2*N → ¬ r ∣ m then (1:ℝ) else 0) ∧
    (∑ d ∈ S, w d * (Q / (d.totient : ℝ))) = Q * rosserEval P primeDensity z false L := by
  dsimp only
  let P := sixthRootPrimes N
  let z := ⌊((2 * N : ℕ) : ℝ) ^ (1/6 : ℝ)⌋₊ + 1
  let L := ((2 * N : ℕ) : ℝ) ^ (49/100 : ℝ)
  let S := (Icc 1 (2*N)).filter (fun d : ℕ => Odd d ∧ d ^ 100 ≤ (2*N) ^ 49)
  let w := rosserCoefficient P z false L
  have hp (p : ℕ) (h : p ∈ P) := (mem_sixthRootPrimes N p).mp h
  have hP (p : ℕ) (h : p ∈ P) : p.Prime := (hp p h).1
  have hz (p : ℕ) (h : p ∈ P) : p < z :=
    Nat.lt_succ_of_le ((sixthPow_le_iff_le_floor_root p (2*N)).mp (hp p h).2.2)
  have hL : 1 < L := by
    apply Real.one_lt_rpow
    · exact_mod_cast (show 1 < 2*N by omega)
    · norm_num
  have hs (d : ℕ) (hw : w d ≠ 0) : d ∈ S ∧ d ∣ sixthRootPrimorial N := by
    have hd := rosser_dvd_of_ne_zero P z false L d hw
    have hlev : (d : ℝ) < L := by
      by_contra! h
      exact hw (rosserCoefficient_eq_zero_of_level P hP z false L hL d h)
    exact ⟨mem_level_of_prime_product_dvd N d hN P (fun p h => ⟨hP p h, (hp p h).2.1⟩)
      hd hlev, hd⟩
  refine ⟨fun d _ => abs_rosserCoefficient_le_one P z false L d, ?_, ?_⟩
  · exact sixthRoot_pointwise_minorant N w hs (rosserCoefficient_isLowerMoebius P hP z hz L)
  · calc
      (∑ d ∈ S, w d * (Q / (d.totient : ℝ))) =
          ∑ d ∈ (sixthRootPrimorial N).divisors, w d * (Q / (d.totient : ℝ)) :=
        sum_model_eq_primorial_divisors S _ (sixthRootPrimorial_ne_zero N) w _ hs
      _ = Q * (∑ d ∈ (sixthRootPrimorial N).divisors, w d * primeDensity d) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d _
        rw [primeDensity_apply, div_eq_mul_inv]
        ring
      _ = Q * rosserEval P primeDensity z false L :=
        congrArg (fun a : ℝ => Q * a)
          (rosser_main_sum P hP z false L primeDensity primeDensity_multiplicative)

end Erdos287Sieve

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

/-!
The analytic transfer used in the sixth-root lower sieve. The prime count and
Mertens product are explicit. The sieve estimate is only needed at the one
strictly positive error chosen in the proof.
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace Erdos287Mass

def bandPrimes (n : ℕ) : ℝ :=
  ((Icc ((n+2)/2) n).filter Nat.Prime).card

def mertensProduct (z : ℕ) : ℝ :=
  ∏ p ∈ z.primesLE, (1 - 1 / (p : ℝ))

def lowerProfile (s : ℝ) : ℝ :=
  2 * Real.exp Real.eulerMascheroniConstant * Real.log (s-1) / s

private lemma log_lower : (331:ℝ)/500 < Real.log (97/50:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (100/97:ℝ) by norm_num)
  have eqn : Real.log (97/50:ℝ) = Real.log 2 - Real.log (100/97:ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [eqn]
  linarith only [h, Real.log_two_gt_d9]

/-- With the actual dyadic prime count and Euler product, eventual lower
Rosser estimates imply the exact (7/4) model-mass bound in the reduction. -/
theorem eventual_model_mass (z : ℕ → ℕ) (s T E : ℕ → ℝ)
    (hz : Tendsto z atTop atTop)
    (hq : Tendsto (fun n : ℕ => bandPrimes n * Real.log n / n)
      atTop (𝓝 (1/2 : ℝ)))
    (hm : Tendsto (fun n => mertensProduct (z n) * Real.log (z n))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))))
    (hscale : Tendsto (fun n : ℕ => Real.log n / Real.log (z n))
      atTop (𝓝 (6 : ℝ)))
    (hs : Tendsto s atTop (𝓝 (147/50 : ℝ)))
    (hT : ∀ᶠ n in atTop, (327:ℝ)/500 ≤ T n)
    (hros : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      2 * T n * mertensProduct (z n) * (lowerProfile (s n) - ε) ≤ E n) :
    ∀ᶠ n : ℕ in atTop, (7:ℝ)/4 * n / (Real.log n)^2 ≤ bandPrimes n * E n := by
  let g := Real.exp Real.eulerMascheroniConstant
  let e := g / 1000
  have hg : 0 < g := Real.exp_pos _
  have he : 0 < e := by dsimp [e]; positivity
  have hprof : ContinuousAt lowerProfile (147/50 : ℝ) := by
    unfold lowerProfile
    fun_prop (disch := norm_num)
  have hlim := (hprof.tendsto.comp hs).sub_const e
  have hvalue : lowerProfile (147/50) - e =
      g * (2 * Real.log (97/50 : ℝ)/(147/50) - 1/1000) := by
    unfold lowerProfile
    dsimp [e, g]
    rw [show (147/50:ℝ)-1 = 97/50 by norm_num]
    ring
  have hpos : 0 < lowerProfile (147/50) - e := by
    rw [hvalue]
    exact mul_pos hg (by linarith only [log_lower])
  have hbound : (7:ℝ)/4 <
      (1/2) * Real.exp (-Real.eulerMascheroniConstant) * 6 *
        (2 * (327/500) * (lowerProfile (147/50) - e)) := by
    rw [hvalue, Real.exp_neg]
    change 7/4 < 1/2 * g⁻¹ * 6 *
      (2 * (327/500) * (g * (2 * Real.log (97/50 : ℝ)/(147/50) - 1/1000)))
    have cancel (x : ℝ) : 1/2 * g⁻¹ * 6 * (2 * (327/500) * (g * x)) =
        1/2 * 6 * (2 * (327/500) * x) := by
      field_simp [hg.ne']
    rw [cancel]
    linarith only [log_lower]
  have hlim' := ((hq.mul hm).mul hscale).mul (hlim.const_mul (2*(327/500:ℝ)))
  filter_upwards [hlim'.eventually (lt_mem_nhds hbound),
    hlim.eventually (lt_mem_nhds hpos), hT, hros e he, eventually_ge_atTop 2,
    hz.eventually (eventually_ge_atTop 2),
    hm.eventually (lt_mem_nhds (Real.exp_pos _))] with n hn hp ht hr h2 hz2 hM
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hz' : (1 : ℝ) < z n := by exact_mod_cast (show 1 < z n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hln := Real.log_pos hn'
  have hlz := Real.log_pos hz'
  change 0 < lowerProfile (s n) - e at hp
  change 0 < mertensProduct (z n) * Real.log (z n) at hM
  have hM0 : 0 ≤ mertensProduct (z n) := by
    by_contra! h
    exact (mul_nonpos_of_nonpos_of_nonneg h.le hlz.le).not_gt hM
  let b := 2 * ((327:ℝ)/500) * mertensProduct (z n) * (lowerProfile (s n) - e)
  have hb : b ≤ E n := by
    refine le_trans ?_ hr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hM0) hp.le
  have hraw : (7:ℝ)/4 < bandPrimes n * b * (Real.log n)^2 / n := by
    refine lt_of_lt_of_eq hn ?_
    change (bandPrimes n * Real.log n / n) * (mertensProduct (z n) * Real.log (z n)) *
      (Real.log n / Real.log (z n)) * (2 * (327/500) * (lowerProfile (s n) - e)) = _
    dsimp [b]
    field_simp [hn0.ne', hlz.ne']
  apply (div_le_iff₀ (sq_pos_of_pos hln)).2
  refine ((lt_div_iff₀ hn0).mp hraw).le.trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left hb (by unfold bandPrimes; positivity)

end Erdos287Mass



end

open Filter
open scoped Topology

namespace Erdos287Cutoff

noncomputable def cutoff (n : ℕ) : ℕ := ⌊(2 * (n : ℝ)) ^ (1 / 6 : ℝ)⌋₊

/-- The integer-power threshold retains a prime exactly at the sixth root. -/
theorem le_cutoff_iff (p n : ℕ) : p ≤ cutoff n ↔ p ^ 6 ≤ 2 * n := by
  have h : 0 ≤ 2 * (n : ℝ) := by positivity
  rw [cutoff, Nat.le_floor_iff (Real.rpow_nonneg h _)]
  have heq : ((2 * (n : ℝ)) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = 2 * n := by
    rw [← Real.rpow_mul_natCast h]
    norm_num
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg p) (Real.rpow_nonneg h _) (by decide : (6 : ℕ) ≠ 0),
    heq]
  exact_mod_cast Iff.rfl

private theorem log_level_ratio (a : ℝ) :
    Tendsto (fun n : ℕ => Real.log ((2 * (n : ℝ)) ^ a) / Real.log n) atTop (𝓝 a) := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero := (tendsto_const_nhds (x := Real.log 2)).div_atTop ht
  have hlim := (hzero.add_const 1).const_mul a
  simp only [zero_add, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [Function.comp_apply]
  rw [Real.log_rpow (by positivity : 0 < 2 * (n : ℝ)), Real.log_mul (by norm_num) hn0.ne']
  field_simp [(Real.log_pos hn1).ne']

private theorem root_atTop :
    Tendsto (fun n : ℕ => (2 * (n : ℝ)) ^ (1 / 6 : ℝ)) atTop atTop := by
  apply (tendsto_rpow_atTop (by norm_num : 0 < (1/6:ℝ))).comp
  exact (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 2)).2 tendsto_natCast_atTop_atTop

theorem cutoff_atTop : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp root_atTop

private theorem log_rounded {y : ℕ → ℝ}
    (hy : Tendsto (fun n : ℕ => y n / (2 * (n : ℝ)) ^ (1 / 6 : ℝ)) atTop (𝓝 1))
    (hypos : ∀ᶠ n in atTop, 0 < y n) :
    Tendsto (fun n : ℕ => Real.log (y n) / Real.log n) atTop (𝓝 (1 / 6 : ℝ)) := by
  have hlog := hy.log one_ne_zero
  simp only [Real.log_one] at hlog
  have herr := hlog.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim := herr.add (log_level_ratio (1/6))
  simp only [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [hypos, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [Function.comp_apply]
  rw [Real.log_div hn.ne' (Real.rpow_pos_of_pos (by positivity) _).ne']
  ring

private theorem cutoff_rel :
    Tendsto (fun n : ℕ => (cutoff n : ℝ) / (2 * (n : ℝ)) ^ (1 / 6 : ℝ)) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp root_atTop

private theorem log_cutoff : Tendsto (fun n : ℕ => Real.log (cutoff n) / Real.log n)
    atTop (𝓝 (1/6 : ℝ)) := by
  apply log_rounded cutoff_rel
  filter_upwards [cutoff_atTop.eventually (eventually_ge_atTop 1)] with n hn
  exact_mod_cast (show 0 < cutoff n by omega)

/-- Log normalization for the finite Mertens product. -/
theorem normalization : Tendsto (fun n : ℕ => Real.log n / Real.log (cutoff n))
    atTop (𝓝 (6 : ℝ)) := by
  simpa using log_cutoff.inv₀ (by norm_num)

/-- Rosser's strict prime cutoff uses the integer successor at every N. -/
theorem parameter : Tendsto (fun n : ℕ => Real.log ((2 * (n : ℝ)) ^ (49/100:ℝ)) /
    Real.log ((cutoff n : ℝ) + 1)) atTop (𝓝 (147/50 : ℝ)) := by
  have ho := (tendsto_const_nhds (x := (1:ℝ))).div_atTop root_atTop
  have hsucc := cutoff_rel.add ho
  simp only [add_zero, ← add_div] at hsucc
  have hplus := log_rounded hsucc (Eventually.of_forall fun n => by positivity)
  have h := (log_level_ratio (49/100)).div hplus (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  dsimp
  rw [div_div_div_cancel_right₀ (Real.log_pos hn1).ne']

end Erdos287Cutoff

open Finset

namespace Erdos287Sieve

/-- The prime two accounts for the factor two relating the odd local density
to the ordinary Mertens product. -/
theorem real_local_density (z : ℕ) (hz : 2 ≤ z) :
    (∏ p ∈ z.primesLE.filter (fun p : ℕ => 2 < p), (1 - 1 / ((p : ℝ) - 1))) =
      2 * (correction z : ℝ) * Erdos287Mass.mertensProduct z := by
  let P := z.primesLE.filter (fun p : ℕ => 2 < p)
  have hP : (range (z + 1)).filter (fun p : ℕ => 2 < p ∧ p.Prime) = P := by
    ext p
    simp only [P, mem_filter, mem_range, Nat.mem_primesLE]
    constructor
    · rintro ⟨hbound, hgt, hprime⟩
      exact ⟨⟨by omega, hprime⟩, hgt⟩
    · rintro ⟨⟨hle, hprime⟩, hgt⟩
      exact ⟨by omega, hgt, hprime⟩
  have hrat := local_density_product z
  dsimp only at hrat
  rw [hP] at hrat
  have hreal :
      (∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))) =
        (∏ p ∈ P, (1 - 1 / (p : ℝ))) * (correction z : ℝ) := by
    have h := congrArg (Rat.castHom ℝ) hrat
    simp only [map_prod, map_sub, map_div₀, map_one, map_natCast, map_mul] at h
    exact h
  have herase : P = z.primesLE.erase 2 := by
    ext p
    simp only [P, mem_filter, mem_erase, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hle, hp⟩, hgt⟩
      exact ⟨by omega, hle, hp⟩
    · rintro ⟨hne, hle, hp⟩
      have := hp.two_le
      exact ⟨⟨hle, hp⟩, by omega⟩
  have htwo : 2 ∈ z.primesLE := Nat.mem_primesLE.mpr ⟨hz, Nat.prime_two⟩
  have hM : (1 - 1 / (2 : ℝ)) * (∏ p ∈ P, (1 - 1 / (p : ℝ))) =
      Erdos287Mass.mertensProduct z := by
    rw [herase]
    exact mul_prod_erase z.primesLE (fun p : ℕ => 1 - 1 / (p : ℝ)) htwo
  change (∏ p ∈ P, _) = _
  rw [hreal, ← hM]
  ring

end Erdos287Sieve

/-! Normalization of the exact dyadic prime band used by the sixth-root sieve. -/

open Filter Finset Asymptotics
open scoped Topology

noncomputable section

namespace Erdos287Dyadic

private lemma band_card (n : ℕ) :
    ((((Icc ((n+2)/2) n).filter Nat.Prime).card : ℝ)) =
      (n.primeCounting : ℝ) - ((n/2).primeCounting : ℝ) := by
  have heq : (Icc ((n+2)/2) n).filter Nat.Prime = n.primesLE \ (n/2).primesLE := by
    ext p
    by_cases hp : p.Prime <;> simp [hp, Nat.mem_primesLE] <;> omega
  have hsub : (n/2).primesLE ⊆ n.primesLE := by
    intro p hp
    obtain ⟨h, hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, hp⟩
  have hle := Finset.card_le_card hsub
  rw [heq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub hle]
  simp

/-- Pass from the usual real-variable PNT to the exact integer interval
floor(n/2) < p ≤ n, including odd endpoints. -/
theorem band_limit_of_pnt
    (hP : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x)
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ((((Icc ((n+2)/2) n).filter Nat.Prime).card : ℝ)) *
      Real.log n / n) atTop (𝓝 (1/2 : ℝ)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hhalf : Tendsto (fun n : ℕ => (n : ℝ)/2) atTop atTop :=
    hnat.atTop_div_const (by norm_num)
  have hlog := Real.tendsto_log_atTop.comp hhalf
  have hratio : Tendsto (fun n : ℕ => Real.log n / Real.log ((n:ℝ)/2)) atTop (𝓝 1) := by
    have h := (hlog.const_div_atTop (Real.log 2)).add_const 1
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hl := (Real.log_pos (show 1 < (n:ℝ)/2 by linarith)).ne'
    change Real.log 2 / Real.log ((n:ℝ)/2) + 1 = Real.log n / Real.log ((n:ℝ)/2)
    apply (eq_div_iff hl).2
    rw [add_mul, div_mul_cancel₀ _ hl, one_mul,
      Real.log_div (by linarith : (n:ℝ) ≠ 0) (by norm_num)]
    ring
  have hfloor (n : ℕ) : ⌊(n:ℝ)/2⌋₊ = n/2 := by
    symm
    simpa using Nat.mul_cast_floor_div_cancel (n := 2) (by decide) ((n:ℝ)/2)
  have h := (hP.comp hnat).sub (((hP.comp hhalf).mul hratio).div_const (2:ℝ))
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hl := (Real.log_pos (show 1 < (n:ℝ)/2 by linarith)).ne'
  change (n.primeCounting : ℝ) * Real.log n / n -
    ((Nat.primeCounting ⌊(n:ℝ)/2⌋₊ : ℝ) * Real.log ((n:ℝ)/2) / ((n:ℝ)/2) *
      (Real.log n / Real.log ((n:ℝ)/2))) / 2 = _
  rw [hfloor, band_card]
  field_simp [show (n:ℝ) ≠ 0 by linarith, hl]


end Erdos287Dyadic
end

open Filter Asymptotics

namespace Erdos287Sieve

/-- The real prime-counting PNT from the Chebyshev PNT. The required
Chebyshev comparison and Abel summation are available in Mathlib 4.33. -/
theorem primeCounting_pnt_of_psi_pnt
    (hpsi : Chebyshev.psi ~[atTop] (fun x : ℝ => x)) :
    (fun x : ℝ => (⌊x⌋₊.primeCounting : ℝ)) ~[atTop] (fun x => x / Real.log x) := by
  have hsqrt : Real.sqrt =o[atTop] (fun x : ℝ => x) := by
    apply (isLittleO_iff_tendsto' (by filter_upwards with x hx; simp_all)).mpr
    apply Real.tendsto_sqrt_atTop.inv_tendsto_atTop.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change (Real.sqrt x)⁻¹ = Real.sqrt x / x
    have hp := Real.sqrt_pos.mpr hx
    have hs := Real.sq_sqrt hx.le
    field_simp
    nlinarith
  have htheta : Chebyshev.theta ~[atTop] (fun x : ℝ => x) := by
    apply (hpsi.sub_isLittleO (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hsqrt)).congr_left
    filter_upwards with x
    change Chebyshev.psi x - (Chebyshev.psi x - Chebyshev.theta x) = Chebyshev.theta x
    ring
  have ht : (Chebyshev.theta / Real.log) ~[atTop] (fun x : ℝ => x / Real.log x) :=
    htheta.div IsEquivalent.refl
  apply (ht.add_isLittleO Chebyshev.integral_theta_div_log_sq_isLittleO).congr_left
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  exact (Chebyshev.primeCounting_eq_theta_div_log_add_integral hx).symm

end Erdos287Sieve

open Filter Finset
open scoped Topology Classical
open Chen.LinearSieve

namespace Erdos287Assembly

noncomputable section

private abbrev level (n : ℕ) := (2 * (n : ℝ)) ^ (49/100 : ℝ)
private abbrev z := Erdos287Cutoff.cutoff
private abbrev primes := Erdos287Sieve.sixthRootPrimes
private abbrev s (n : ℕ) := Real.log (level n) / Real.log ((z n : ℝ) + 1)
private abbrev model (n : ℕ) := rosserEval (primes n) primeDensity (z n + 1) false (level n)

abbrev WeightTarget : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    let P := (Icc ((N+2)/2) N).filter Nat.Prime
    let D := (Icc 1 (2*N)).filter (fun d : ℕ => Odd d ∧ d^100 ≤ (2*N)^49)
    ∃ w : ℕ → ℝ, (∀ d ∈ D, |w d| ≤ 1) ∧
      (∀ m : ℕ, m % 2 = 1 →
        (∑ d ∈ D, if d ∣ m then w d else 0) ≤
          if ∀ r : ℕ, r.Prime → r^6 ≤ 2*N → ¬ r ∣ m then (1:ℝ) else 0) ∧
      (7:ℝ)/4 * N / (Real.log N)^2 ≤
        ∑ d ∈ D, w d * ((P.card : ℝ) / (d.totient : ℝ))

/-- The public calibrated lower bound restricted to the compact interval [2.9,3]. -/
abbrev CalibratedLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℝ in atTop, ∀ y : ℕ, 2 ≤ y →
    (29/10:ℝ) ≤ Real.log D / Real.log ((y+1:ℕ):ℝ) →
    Real.log D / Real.log ((y+1:ℕ):ℝ) ≤ 3 →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
    sieveProduct P primeDensity (y+1) *
      (Erdos287Mass.lowerProfile (Real.log D / Real.log ((y+1:ℕ):ℝ)) - ε) ≤
        rosserEval P primeDensity (y+1) false D

private theorem density_eq (n : ℕ) (hz : 2 ≤ z n) :
    sieveProduct (primes n) primeDensity (z n + 1) =
      2 * (Erdos287Sieve.correction (z n) : ℝ) * Erdos287Mass.mertensProduct (z n) := by
  have hset : primes n = (z n).primesLE.filter (fun p : ℕ => 2 < p) := by
    ext p
    simp only [primes, Erdos287Sieve.mem_sixthRootPrimes, mem_filter, Nat.mem_primesLE,
      z, Erdos287Cutoff.le_cutoff_iff]
    tauto
  have hsmall (p : ℕ) (hp : p ∈ primes n) : p < z n + 1 :=
    Nat.lt_succ_of_le ((Erdos287Cutoff.le_cutoff_iff _ _).2
      ((Erdos287Sieve.mem_sixthRootPrimes n p).1 hp).2.2)
  rw [sieveProduct_eq_prod _ _ _ hsmall, hset, ← Erdos287Sieve.real_local_density _ hz]
  apply prod_congr rfl
  intro p hp
  have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  simp [primeDensity_apply, Nat.totient_prime hprime, Nat.cast_sub hprime.one_le, one_div]

/-- A concrete Rosser weight witnesses exactly the upstream first hypothesis. -/
theorem weights_from_analytic_inputs
    (hcal : CalibratedLower)
    (hmertens : Tendsto (fun y : ℕ => Erdos287Mass.mertensProduct y * Real.log y)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))))
    (hband : Tendsto (fun n : ℕ => Erdos287Mass.bandPrimes n * Real.log n / n)
      atTop (𝓝 (1/2 : ℝ))) : WeightTarget := by
  have hD : Tendsto level atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (49/100:ℝ))).comp
    ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 2)).2 tendsto_natCast_atTop_atTop)
  have hparam : Tendsto s atTop (𝓝 (147/50 : ℝ)) := Erdos287Cutoff.parameter
  have hcor : ∀ᶠ n in atTop, (327:ℝ)/500 ≤ (Erdos287Sieve.correction (z n) : ℝ) := by
    filter_upwards [Erdos287Cutoff.cutoff_atTop.eventually (eventually_ge_atTop 100)] with n hn
    have hh : (((327:ℚ)/500 : ℚ) : ℝ) ≤ (Erdos287Sieve.correction (z n) : ℝ) :=
      Rat.cast_le.mpr (Erdos287Sieve.correction_lower _ hn)
    norm_num at hh ⊢
    exact hh
  have hros (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      2 * (Erdos287Sieve.correction (z n) : ℝ) * Erdos287Mass.mertensProduct (z n) *
        (Erdos287Mass.lowerProfile (s n) - ε) ≤ model n := by
    filter_upwards [hD.eventually (hcal ε hε),
      Erdos287Cutoff.cutoff_atTop.eventually (eventually_ge_atTop 2),
      hparam.eventually (lt_mem_nhds (by norm_num : (29/10:ℝ) < 147/50)),
      hparam.eventually (gt_mem_nhds (by norm_num : (147/50:ℝ) < 3))] with n h hn ha hb
    rw [← density_eq n hn]
    have ha' : (29/10:ℝ) ≤ Real.log (level n) / Real.log (((z n+1:ℕ):ℝ)) := by
      simpa [s] using ha.le
    have hb' : Real.log (level n) / Real.log (((z n+1:ℕ):ℝ)) ≤ 3 := by
      simpa [s] using hb.le
    have h' := h (z n) hn ha' hb' (primes n)
      (fun p hp => ((Erdos287Sieve.mem_sixthRootPrimes n p).1 hp).1)
      (fun p hp => ((Erdos287Sieve.mem_sixthRootPrimes n p).1 hp).2.1)
    simpa only [Nat.cast_add, Nat.cast_one, s, model] using h'
  have hmass := Erdos287Mass.eventual_model_mass z s
    (fun n => (Erdos287Sieve.correction (z n) : ℝ)) model Erdos287Cutoff.cutoff_atTop hband
    (hmertens.comp Erdos287Cutoff.cutoff_atTop) Erdos287Cutoff.normalization hparam hcor hros
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hmass.and (eventually_ge_atTop (1:ℕ)))
  refine ⟨B, fun N hN => ?_⟩
  obtain ⟨hm, hpos⟩ := hB N hN
  have hf := Erdos287Sieve.rosser_sixthRoot_finite N hpos (Erdos287Mass.bandPrimes N)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hf
  refine ⟨rosserCoefficient (primes N) (z N + 1) false (level N), hf.1, hf.2.1, ?_⟩
  exact hm.trans_eq hf.2.2.symm

end
end Erdos287Assembly

open Filter Asymptotics
open scoped Topology

namespace Erdos287Assembly

/-- Specialize the calibrated Rosser theorem at the exponents of the PR. -/
theorem sixth_root_weights : WeightTarget := by
  apply weights_from_analytic_inputs
  · intro ε hε
    simpa only [Chen.LinearSieve.sieveParameter, Erdos287Mass.lowerProfile,
      Nat.cast_add, Nat.cast_one] using
      Chen.LinearSieve.eventually_rosser_lower_polynomial_calibrated (29/10) 3 ε
        (by norm_num) (by norm_num) (by norm_num) hε
  · exact Chen.primeEulerProduct_mul_log_tendsto
  · apply Erdos287Dyadic.band_limit_of_pnt
    have hp := Erdos287Sieve.primeCounting_pnt_of_psi_pnt Chen.chebyshevPsi_isEquivalent
    have hn : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
    have h := (isEquivalent_iff_tendsto_one hn).mp hp
    apply h.congr
    intro x
    change (⌊x⌋₊.primeCounting : ℝ) / (x / Real.log x) = _
    simp only [div_div_eq_mul_div]

end Erdos287Assembly

#print axioms Erdos287Assembly.sixth_root_weights
