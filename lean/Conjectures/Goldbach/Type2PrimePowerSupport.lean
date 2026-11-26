import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace GoldbachTypeTwoSupport

/-- Summing the square-root cutoff over possible short factors costs only √B. -/
private theorem sum_base_cutoffs (n B : ℕ) :
    (∑ i ∈ range B, ((n / (i + 1)).sqrt : ℝ)) ≤
      2 * Real.sqrt n * Real.sqrt B := by
  induction B with
  | zero => simp
  | succ b ih =>
    let r := Real.sqrt (b : ℝ)
    let s := Real.sqrt ((b : ℝ) + 1)
    let c : ℝ := (n / (b + 1)).sqrt
    have hrs : r ≤ s := Real.sqrt_le_sqrt (by linarith)
    have hprod : (s + r) * (s - r) = 1 := by
      have hb := Real.sq_sqrt (show 0 ≤ (b : ℝ) by positivity)
      have hb' := Real.sq_sqrt (show 0 ≤ (b : ℝ) + 1 by positivity)
      dsimp [r, s]
      nlinarith
    have hnat : (n / (b + 1)).sqrt ^ 2 * (b + 1) ≤ n :=
      (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
    have hsquare : c ^ 2 * ((b : ℝ) + 1) ≤ (n : ℝ) := by
      dsimp [c]
      exact_mod_cast hnat
    have hcs : c * s ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ (b : ℝ) + 1 by positivity)]
      exact hsquare
    have hc : 0 ≤ c := Nat.cast_nonneg _
    have hsum : c * (s + r) ≤ 2 * Real.sqrt n := by
      nlinarith only [hcs, mul_nonneg hc (sub_nonneg.mpr hrs)]
    have hstep : c ≤ (2 * Real.sqrt n) * (s - r) := by
      calc
        c = (c * (s + r)) * (s - r) := by rw [mul_assoc, hprod, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hrs)
    rw [sum_range_succ, Nat.cast_succ]
    change _ + c ≤ 2 * Real.sqrt n * s
    change _ ≤ 2 * Real.sqrt n * r at ih
    linarith

end GoldbachTypeTwoSupport

/-- Uniform support estimate for the proper-power cofactor discarded from a Type II band. -/
private theorem GoldbachTypeTwoSupport.power_multiple_count :
    ∀ (n B : ℕ) (s : Finset ℕ),
      (∀ m ∈ s, m ≤ n ∧ ∃ a p k : ℕ,
        1 ≤ a ∧ a ≤ B ∧ 2 ≤ p ∧ 2 ≤ k ∧ m = a * p ^ k) →
      (s.card : ℝ) ≤ 2 * Real.sqrt n * Real.sqrt B * (Nat.log 2 n : ℝ) := by
  intro n B s hs
  let row (i : ℕ) := ((Icc 1 (n / (i + 1)).sqrt) ×ˢ (Icc 1 (Nat.log 2 n))).image
    (fun z : ℕ × ℕ => (i + 1) * z.1 ^ z.2)
  have hcover : s ⊆ (range B).biUnion row := by
    intro m hm
    obtain ⟨hmn, a, p, k, ha, haB, hp, hk, heq⟩ := hs m hm
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have hpow : p ^ k ≤ n / (i + 1) := by
      apply (Nat.le_div_iff_mul_le (Nat.succ_pos i)).2
      simpa [heq, Nat.mul_comm] using hmn
    have hbase : p ≤ (n / (i + 1)).sqrt := Nat.le_sqrt'.2
      ((Nat.pow_le_pow_right (by omega : 0 < p) hk).trans hpow)
    have hexp : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp k).trans (hpow.trans (Nat.div_le_self _ _)))
    apply mem_biUnion.mpr
    refine ⟨i, mem_range.mpr (by omega), mem_image.mpr ?_⟩
    exact ⟨(p, k), mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hbase⟩,
      mem_Icc.mpr ⟨by omega, hexp⟩⟩, heq.symm⟩
  have hrow (i : ℕ) : (row i).card ≤ (n / (i + 1)).sqrt * Nat.log 2 n := by
    unfold row
    simpa using (card_image_le (s := (Icc 1 (n / (i + 1)).sqrt) ×ˢ Icc 1 (Nat.log 2 n))
      (f := fun z : ℕ × ℕ => (i + 1) * z.1 ^ z.2))
  have hcard : s.card ≤ ∑ i ∈ range B, (n / (i + 1)).sqrt * Nat.log 2 n :=
    (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun i _ => hrow i))
  calc
    (s.card : ℝ) ≤ ∑ i ∈ range B, ((n / (i + 1)).sqrt : ℝ) * (Nat.log 2 n : ℝ) := by
      exact_mod_cast hcard
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (GoldbachTypeTwoSupport.sum_base_cutoffs n B)
      (Nat.cast_nonneg _)

/-- Count the indices at which restricting the cofactor to primes changes the Type II weight. -/
theorem Conjectures.Goldbach.Type2PrimePowerSupport :
    ∀ n U B : ℕ,
      let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
      let coeff := fun (v : ℕ → ℝ) (m : ℕ) =>
        ∑ a ∈ m.divisors.filter (fun a => U < a ∧ a ≤ B ∧ U < m / a),
          (∑ d ∈ a.divisors.filter (fun d => U < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
            v (m / a)
      (((Finset.range (n + 1)).filter
        (fun m => coeff ArithmeticFunction.vonMangoldt m ≠ coeff w m)).card : ℝ) ≤
          2 * Real.sqrt n * Real.sqrt B * (Nat.log 2 n : ℝ) := by
  intro n U B w coeff
  apply GoldbachTypeTwoSupport.power_multiple_count
  intro m hm
  obtain ⟨hmn, hdiff⟩ := mem_filter.mp hm
  refine ⟨Nat.le_of_lt_succ (mem_range.mp hmn), ?_⟩
  obtain ⟨a, ha, hcofactor⟩ : ∃ a ∈ m.divisors.filter (fun a => U < a ∧ a ≤ B ∧ U < m / a),
      ArithmeticFunction.vonMangoldt (m / a) ≠ w (m / a) := by
    by_contra! hagree
    exact hdiff (sum_congr rfl fun a ha => by rw [hagree a ha])
  obtain ⟨hadiv, _, haB, _⟩ := mem_filter.mp ha
  have hnotprime : ¬ Nat.Prime (m / a) := by
    intro hp
    exact hcofactor (by simp [w, hp, ArithmeticFunction.vonMangoldt_apply_prime hp])
  have hnz : ArithmeticFunction.vonMangoldt (m / a) ≠ 0 := by
    simpa [w, hnotprime] using hcofactor
  obtain ⟨p, k, hp, hk, hpow⟩ := (isPrimePow_nat_iff _).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnz)
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [pow_one] at hpow
    exact hnotprime (hpow ▸ hp)
  refine ⟨a, p, k, Nat.pos_of_mem_divisors hadiv, haB, hp.two_le, by omega, ?_⟩
  rw [hpow, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hadiv)]
