/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BLS082.Defs.Hyperbolic
public import BLS082.Proofs.ApolarityAndRP1Rolle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Sum

public section

namespace BLS082

open Polynomial

/-- The apolarity polynomial subspace `widehat{V_K^⊥}` of Proposition 3.2 equation (4): the `ℝ`-linear span of
`{ X^k * (X - C (u α))^(d - μ α) | 2 ≤ μ α, k ≤ μ α - 2 }`. -/
@[expose] noncomputable def prop32Subspace (d : ℕ) {r : ℕ} (u : Fin r → ℝ) (μ : Fin r → ℕ) : Submodule ℝ (Polynomial ℝ) :=
  Submodule.span ℝ { p : Polynomial ℝ |
    ∃ (α : Fin r) (k : ℕ), 2 ≤ μ α ∧ k ≤ μ α - 2 ∧
      p = Polynomial.X ^ k * (Polynomial.X - Polynomial.C (u α)) ^ (d - μ α) }

private lemma poly_eq_sum_range_of_natDegree_le {p : Polynomial ℝ} {N : ℕ} (hp : p.natDegree ≤ N) :
    p = ∑ k ∈ Finset.range (N + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    simp only [Finset.mem_range] at hn
    omega

private lemma eval_eq_sum_range_of_natDegree_le {p : Polynomial ℝ} {N : ℕ} (hp : p.natDegree ≤ N)
    (a : ℝ) :
    p.eval a = ∑ k ∈ Finset.range (N + 1), p.coeff k * a ^ k := by
  conv_lhs => rw [poly_eq_sum_range_of_natDegree_le hp]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma choose_add_one_self (a : ℕ) : (a + 1).choose a = a + 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.choose_succ_succ, ih, Nat.choose_self]

private lemma add_one_mul_choose_eq : ∀ a k : ℕ, k ≤ a →
    (a + 1) * a.choose k = (a + 1 - k) * (a + 1).choose k
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp
  | a + 1, 0, _ => by simp
  | a + 1, k + 1, hk => by
    by_cases hka : k + 1 ≤ a
    · have h1 := add_one_mul_choose_eq a k (by omega)
      have h2 := add_one_mul_choose_eq a (k + 1) hka
      have hD : (a + 1).choose (k + 1) = a.choose k + a.choose (k + 1) :=
        Nat.choose_succ_succ a k
      have hE : (a + 1 + 1).choose (k + 1) = (a + 1).choose k + (a + 1).choose (k + 1) :=
        Nat.choose_succ_succ (a + 1) k
      have hsub1 : a + 1 + 1 - (k + 1) = a + 1 - k := by omega
      have hsub2 : a + 1 - (k + 1) + 1 = a + 1 - k := by omega
      rw [hsub1, hE]
      calc (a + 1 + 1) * (a + 1).choose (k + 1)
          = (a + 1) * (a + 1).choose (k + 1) + (a + 1).choose (k + 1) := by ring
        _ = (a + 1) * (a.choose k + a.choose (k + 1)) + (a + 1).choose (k + 1) := by rw [hD]
        _ = (a + 1) * a.choose k + (a + 1) * a.choose (k + 1) + (a + 1).choose (k + 1) := by ring
        _ = (a + 1 - k) * (a + 1).choose k + (a + 1 - (k + 1)) * (a + 1).choose (k + 1) +
            (a + 1).choose (k + 1) := by rw [h1, h2]
        _ = (a + 1 - k) * (a + 1).choose k +
            ((a + 1 - (k + 1)) + 1) * (a + 1).choose (k + 1) := by ring
        _ = (a + 1 - k) * ((a + 1).choose k + (a + 1).choose (k + 1)) := by rw [hsub2]; ring
    · have hk_eq : k = a := by omega
      rw [hk_eq]
      rw [Nat.choose_self, choose_add_one_self (a + 1)]
      have hsub : a + 1 + 1 - (a + 1) = 1 := by omega
      rw [hsub, one_mul, mul_one]

private lemma choose_sub_mul_descFactorial (m : ℕ) :
    ∀ j k : ℕ, j ≤ m → k ≤ m - j →
      (m - j).choose k * m.descFactorial j = m.choose k * (m - k).descFactorial j
  | 0, k, _, _ => by simp
  | j + 1, k, hj, hk => by
    have ih := choose_sub_mul_descFactorial m j k (by omega) (by omega)
    have habs := add_one_mul_choose_eq (m - (j + 1)) k hk
    have hmj : m - (j + 1) + 1 = m - j := by omega
    rw [hmj] at habs
    rw [show m - j - k = m - k - j by omega] at habs
    calc (m - (j + 1)).choose k * m.descFactorial (j + 1)
        = ((m - j) * (m - (j + 1)).choose k) * m.descFactorial j := by
          rw [Nat.descFactorial_succ]; ring
      _ = ((m - k - j) * (m - j).choose k) * m.descFactorial j := by rw [habs]
      _ = (m - k - j) * ((m - j).choose k * m.descFactorial j) := by ring
      _ = (m - k - j) * (m.choose k * (m - k).descFactorial j) := by rw [ih]
      _ = m.choose k * ((m - k - j) * (m - k).descFactorial j) := by ring
      _ = m.choose k * (m - k).descFactorial (j + 1) := by rw [Nat.descFactorial_succ]

private lemma descFactorial_pos_of_le (m : ℕ) : ∀ j ≤ m, 0 < m.descFactorial j
  | 0, _ => by simp
  | j + 1, hj => by
    rw [Nat.descFactorial_succ]
    exact Nat.mul_pos (by omega) (descFactorial_pos_of_le m j (by omega))

private lemma coeff_X_sub_C_pow (a : ℝ) (n k : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ n).coeff k =
      if k ≤ n then (-a) ^ (n - k) * (n.choose k : ℝ) else 0 := by
  have hpow : (Polynomial.X - Polynomial.C a) ^ n =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C ((-a) ^ (n - i) * (n.choose i : ℝ)) * Polynomial.X ^ i := by
    have hsub : (Polynomial.X - Polynomial.C a : Polynomial ℝ) = Polynomial.X + Polynomial.C (-a) := by
      rw [map_neg]; ring
    rw [hsub, add_pow]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← map_pow, ← map_natCast Polynomial.C, map_mul]
    ring
  rw [hpow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma coeff_iterate_derivative (q : Polynomial ℝ) :
    ∀ j i : ℕ, (Polynomial.derivative^[j] q).coeff i =
      q.coeff (i + j) * ((i + j).descFactorial j : ℝ) := by
  intro j
  induction j with
  | zero => intro i; simp
  | succ j ih =>
    intro i
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (i + 1)]
    have hadd : i + 1 + j = i + (j + 1) := by omega
    have hdesc : (i + (j + 1)).descFactorial (j + 1) =
        (i + 1) * (i + 1 + j).descFactorial j := by
      rw [Nat.descFactorial_succ]
      have hsub : i + (j + 1) - j = i + 1 := by omega
      rw [hsub, hadd]
    rw [hdesc]
    push_cast
    rw [hadd]
    ring

private lemma derivative_X_sub_C_pow_succ (a : ℝ) (t : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ (t + 1)).derivative =
      Polynomial.C ((t + 1 : ℕ) : ℝ) * (Polynomial.X - Polynomial.C a) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Polynomial.derivative_mul, ih]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one]
    rw [Nat.cast_succ (t + 1), map_add, map_one, pow_succ (Polynomial.X - Polynomial.C a) t]
    ring

private lemma iterate_derivative_X_sub_C_pow_mul (a : ℝ) (n : ℕ) (g : Polynomial ℝ) :
    ∀ k ≤ n, ∃ h : Polynomial ℝ,
      Polynomial.derivative^[k] ((Polynomial.X - Polynomial.C a) ^ n * g) =
        (Polynomial.X - Polynomial.C a) ^ (n - k) * h ∧
      h.eval a = (n.descFactorial k : ℝ) * g.eval a := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨g, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨h, heq, hev⟩ := ih (by omega)
    refine ⟨Polynomial.C ((n - k : ℕ) : ℝ) * h +
      (Polynomial.X - Polynomial.C a) * h.derivative, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', heq]
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      rw [hnk, Polynomial.derivative_mul, derivative_X_sub_C_pow_succ, pow_succ]
      ring
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero, hev]
      rw [Nat.descFactorial_succ, Nat.cast_mul]
      ring

private lemma natDegree_prod_X_sub_C_pow_le {ι : Type*} (s : Finset ι)
    (v : ι → ℝ) (e : ι → ℕ) :
    (∏ γ ∈ s, (Polynomial.X - Polynomial.C (v γ)) ^ (e γ)).natDegree ≤ ∑ γ ∈ s, e γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine le_trans Polynomial.natDegree_mul_le (add_le_add ?_ ih)
    exact le_trans Polynomial.natDegree_pow_le (by simp)

private noncomputable def apolarEval (m : ℕ) (q f : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    q.coeff (m - k) * f.coeff k * (-1 : ℝ) ^ (m - k) / (m.choose k : ℝ)

private lemma apolarEval_sum_smul {ι : Type*} (s : Finset ι) (m : ℕ) (q : Polynomial ℝ)
    (c : ι → ℝ) (f : ι → Polynomial ℝ) :
    apolarEval m q (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * apolarEval m q (f i) := by
  unfold apolarEval
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      q.coeff (m - k) * (∑ i ∈ s, c i * (f i).coeff k) * (-1 : ℝ) ^ (m - k) / (m.choose k : ℝ) =
      ∑ i ∈ s, c i * (q.coeff (m - k) * (f i).coeff k * (-1 : ℝ) ^ (m - k) / (m.choose k : ℝ)) := by
    intro k _
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_sum]

private lemma apolarEval_X_sub_C_pow {m j : ℕ} (hj : j ≤ m) {q : Polynomial ℝ}
    (hq : q.natDegree ≤ m) (a : ℝ) :
    apolarEval m q ((Polynomial.X - Polynomial.C a) ^ (m - j)) =
      ((-1 : ℝ) ^ j / (m.descFactorial j : ℝ)) * (Polynomial.derivative^[j] q).eval a := by
  unfold apolarEval
  have hsub_sum :
      ∑ k ∈ Finset.range (m + 1),
        q.coeff (m - k) * ((Polynomial.X - Polynomial.C a) ^ (m - j)).coeff k *
          (-1 : ℝ) ^ (m - k) / (m.choose k : ℝ) =
      ∑ k ∈ Finset.range (m - j + 1),
        ((-1 : ℝ) ^ j / (m.descFactorial j : ℝ)) *
          (q.coeff (m - k) * ((m - k).descFactorial j : ℝ) * a ^ (m - j - k)) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : m - j + 1 ≤ m + 1))]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkmj : k ≤ m - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkm : k ≤ m := by omega
      rw [coeff_X_sub_C_pow, ite_eq_left hkmj]
      have hchoose_pos : (m.choose k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hkm).ne'
      have hdesc_pos : (m.descFactorial j : ℝ) ≠ 0 := by
        exact_mod_cast (descFactorial_pos_of_le m j hj).ne'
      have hbinom : ((m - j).choose k : ℝ) * (m.descFactorial j : ℝ) =
          (m.choose k : ℝ) * ((m - k).descFactorial j : ℝ) := by
        exact_mod_cast choose_sub_mul_descFactorial m j k hj hkmj
      have hsign : (-a) ^ (m - j - k) * (-1 : ℝ) ^ (m - k) = (-1 : ℝ) ^ j * a ^ (m - j - k) := by
        have hmk : m - k = (m - j - k) + j := by omega
        rw [hmk, neg_eq_neg_one_mul, mul_pow, pow_add]
        have hsq : (-1 : ℝ) ^ (m - j - k) * (-1 : ℝ) ^ (m - j - k) = 1 := by
          rw [← mul_pow]; norm_num
        calc (-1 : ℝ) ^ (m - j - k) * a ^ (m - j - k) *
              ((-1 : ℝ) ^ (m - j - k) * (-1 : ℝ) ^ j)
            = ((-1 : ℝ) ^ (m - j - k) * (-1 : ℝ) ^ (m - j - k)) *
                ((-1 : ℝ) ^ j * a ^ (m - j - k)) := by ring
          _ = (-1 : ℝ) ^ j * a ^ (m - j - k) := by rw [hsq, one_mul]
      rw [div_eq_iff hchoose_pos]
      have hrearr :
          ((-1 : ℝ) ^ j / (m.descFactorial j : ℝ)) *
            (q.coeff (m - k) * ((m - k).descFactorial j : ℝ) * a ^ (m - j - k)) *
            (m.choose k : ℝ) =
          ((-1 : ℝ) ^ j * a ^ (m - j - k)) * q.coeff (m - k) *
            (((m.choose k : ℝ) * ((m - k).descFactorial j : ℝ)) / (m.descFactorial j : ℝ)) := by
        ring
      rw [hrearr, ← hbinom, mul_div_cancel_right₀ _ hdesc_pos, ← hsign]
      ring
    · intro k _ hk
      have hgt : ¬ k ≤ m - j := by
        simp only [Finset.mem_range] at hk
        omega
      rw [coeff_X_sub_C_pow, ite_eq_right hgt]
      simp
  rw [hsub_sum, ← Finset.mul_sum]
  congr 1
  have hdeg_deriv : (Polynomial.derivative^[j] q).natDegree ≤ m - j := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_iterate_derivative]
    have hgt : q.natDegree < N + j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rw [eval_eq_sum_range_of_natDegree_le hdeg_deriv a]
  rw [← Finset.sum_range_reflect (fun i => (Polynomial.derivative^[j] q).coeff i * a ^ i) (m - j + 1)]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkmj : k ≤ m - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : m - j + 1 - 1 - k = m - j - k := by omega
  have hadd1 : m - j - k + j = m - k := by omega
  rw [hsub1, coeff_iterate_derivative, hadd1]

/-- **Proposition 3.2 (dimension of the apolarity polynomial subspace `widehat{V_K^⊥}` in equation (4)).**
For `d ≥ 3`, `r ≥ 2` strictly ordered real roots `u_1 < ⋯ < u_r` with multiplicities
`μ_α ≥ 1` summing to `d`, the subspace `prop32Subspace d u μ` consists precisely of all sums
`∑ α, Pα α * (X - C (u α))^(d - μ α)` with `Pα α = 0` when `μ α ≤ 1` and
`deg(Pα α) ≤ μ α - 2` when `μ α ≥ 2`, and has `ℝ`-dimension `d - r`. -/
theorem proof_prop_3_2_subspace_dim
    {d : ℕ} (hd : 3 ≤ d)
    {r : ℕ} (hr : 2 ≤ r)
    (u : Fin r → ℝ) (hu : StrictMono u)
    (μ : Fin r → ℕ) (hμ_pos : ∀ α, 1 ≤ μ α) (hμ_sum : ∑ α, μ α = d) :
    (∀ p : Polynomial ℝ, p ∈ prop32Subspace d u μ ↔
      ∃ Pα : Fin r → Polynomial ℝ,
        (∀ α, μ α ≤ 1 → Pα α = 0) ∧
        (∀ α, 2 ≤ μ α → (Pα α).natDegree ≤ μ α - 2) ∧
        p = ∑ α : Fin r, Pα α * (Polynomial.X - Polynomial.C (u α)) ^ (d - μ α)) ∧
    Module.finrank ℝ (prop32Subspace d u μ) = d - r := by
  have hmem : ∀ p : Polynomial ℝ, p ∈ prop32Subspace d u μ ↔
      ∃ Pα : Fin r → Polynomial ℝ,
        (∀ α, μ α ≤ 1 → Pα α = 0) ∧
        (∀ α, 2 ≤ μ α → (Pα α).natDegree ≤ μ α - 2) ∧
        p = ∑ α : Fin r, Pα α * (Polynomial.X - Polynomial.C (u α)) ^ (d - μ α) := by
    intro p
    constructor
    · intro hp
      refine Submodule.span_induction (p := fun q _ =>
        ∃ Pα : Fin r → Polynomial ℝ,
          (∀ α, μ α ≤ 1 → Pα α = 0) ∧
          (∀ α, 2 ≤ μ α → (Pα α).natDegree ≤ μ α - 2) ∧
          q = ∑ α : Fin r, Pα α * (Polynomial.X - Polynomial.C (u α)) ^ (d - μ α))
        ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨α, k, hμα, hk, rfl⟩
        refine ⟨fun β => if β = α then Polynomial.X ^ k else 0, ?_, ?_, ?_⟩
        · intro β hβ
          dsimp only
          split_ifs with h
          · subst h; omega
          · rfl
        · intro β hβ
          dsimp only
          split_ifs with h
          · subst h
            simpa [Polynomial.natDegree_X_pow] using hk
          · simp
        · rw [Finset.sum_eq_single α]
          · simp
          · intro β _ hβα
            simp [hβα]
          · intro hnot
            exact absurd (Finset.mem_univ α) hnot
      · exact ⟨fun _ => 0, fun _ _ => rfl, fun _ _ => by simp, by simp⟩
      · rintro x y _ _ ⟨Pα, hP1, hP2, rfl⟩ ⟨Qα, hQ1, hQ2, rfl⟩
        refine ⟨fun α => Pα α + Qα α, ?_, ?_, ?_⟩
        · intro α hα; simp [hP1 α hα, hQ1 α hα]
        · intro α hα
          exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (hP2 α hα) (hQ2 α hα))
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun α _ => by ring)
      · rintro a x _ ⟨Pα, hP1, hP2, rfl⟩
        refine ⟨fun α => Polynomial.C a * Pα α, ?_, ?_, ?_⟩
        · intro α hα; simp [hP1 α hα]
        · intro α hα
          exact le_trans Polynomial.natDegree_mul_le (by simp [hP2 α hα])
        · rw [Polynomial.smul_eq_C_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun α _ => by ring)
    · rintro ⟨Pα, hP1, hP2, rfl⟩
      refine Submodule.sum_mem _ (fun α _ => ?_)
      by_cases h1 : μ α ≤ 1
      · rw [hP1 α h1, zero_mul]
        exact Submodule.zero_mem _
      · have h2 : 2 ≤ μ α := by omega
        have hdeg : (Pα α).natDegree ≤ μ α - 2 := hP2 α h2
        have hP_eq : Pα α =
            ∑ k ∈ Finset.range (μ α - 1), Polynomial.C ((Pα α).coeff k) * Polynomial.X ^ k := by
          have hsub : μ α - 2 + 1 = μ α - 1 := by omega
          rw [← hsub]
          exact poly_eq_sum_range_of_natDegree_le hdeg
        rw [hP_eq, Finset.sum_mul]
        refine Submodule.sum_mem _ (fun k hk => ?_)
        rw [mul_assoc, ← Polynomial.smul_eq_C_mul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨α, k, h2, by simp only [Finset.mem_range] at hk; omega, rfl⟩
  refine ⟨hmem, ?_⟩
  have hμ_le : ∀ α : Fin r, μ α ≤ d := fun α => by
    rw [← hμ_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
  have hsum_sub : ∑ α : Fin r, (μ α - 1) = d - r := by
    have h1 : (∑ α : Fin r, (μ α - 1)) + r = d := by
      calc (∑ α : Fin r, (μ α - 1)) + r
          = (∑ α : Fin r, (μ α - 1)) + ∑ _α : Fin r, 1 := by simp
        _ = ∑ α : Fin r, ((μ α - 1) + 1) := by rw [← Finset.sum_add_distrib]
        _ = ∑ α : Fin r, μ α :=
          Finset.sum_congr rfl (fun α _ => Nat.sub_add_cancel (hμ_pos α))
        _ = d := hμ_sum
    omega
  let I := Σ α : Fin r, Fin (μ α - 1)
  have hcard_I : Fintype.card I = d - r := by
    change Fintype.card (Σ α : Fin r, Fin (μ α - 1)) = d - r
    rw [Fintype.card_sigma]
    simp [hsum_sub]
  let b : I → Polynomial ℝ := fun ⟨α, j⟩ =>
    (Polynomial.X - Polynomial.C (u α)) ^ (d - 2 - j.val)
  have hb_mem : ∀ x : I, b x ∈ prop32Subspace d u μ := by
    rintro ⟨α, j⟩
    have hj_lt : j.val < μ α - 1 := j.isLt
    have h2 : 2 ≤ μ α := by omega
    have hμα_le : μ α ≤ d := hμ_le α
    rw [hmem]
    refine ⟨fun β => if β = α then (Polynomial.X - Polynomial.C (u α)) ^ (μ α - 2 - j.val) else 0,
      ?_, ?_, ?_⟩
    · intro β hβ
      dsimp only
      split_ifs with h
      · subst h; omega
      · rfl
    · intro β _
      dsimp only
      split_ifs with h
      · subst h
        exact le_trans Polynomial.natDegree_pow_le
          (by simp only [Polynomial.natDegree_X_sub_C, mul_one]; omega)
      · simp
    · rw [Finset.sum_eq_single α]
      · simp only [ite_true, ← pow_add]
        dsimp only [b]
        congr 1
        omega
      · intro β _ hβα
        simp [hβα]
      · intro hnot
        exact absurd (Finset.mem_univ α) hnot
  have hspan_eq : Submodule.span ℝ (Set.range b) = prop32Subspace d u μ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact hb_mem x
    · rw [prop32Subspace, Submodule.span_le]
      rintro _ ⟨α, k, h2, hk, rfl⟩
      have hμα_le : μ α ≤ d := hμ_le α
      have hXk : (Polynomial.X : Polynomial ℝ) ^ k =
          ∑ l ∈ Finset.range (k + 1),
            Polynomial.C ((u α) ^ (k - l) * (k.choose l : ℝ)) *
              (Polynomial.X - Polynomial.C (u α)) ^ l := by
        have hX : (Polynomial.X : Polynomial ℝ) =
            (Polynomial.X - Polynomial.C (u α)) + Polynomial.C (u α) := by ring
        conv_lhs => rw [hX, add_pow]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [← map_pow, ← map_natCast Polynomial.C, map_mul]
        ring
      rw [hXk, Finset.sum_mul]
      refine Submodule.sum_mem _ (fun l hl => ?_)
      have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [mul_assoc, ← pow_add, ← Polynomial.smul_eq_C_mul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨α, ⟨μ α - 2 - l, by omega⟩⟩, ?_⟩
      dsimp only [b]
      congr 1
      omega
  have h_indep : ∀ c : I → ℝ, ∑ x : I, c x • b x = 0 → ∀ x : I, c x = 0 := by
    intro c hc x
    rcases x with ⟨β, j0⟩
    have hdown : ∀ t : ℕ, ∀ j : Fin (μ β - 1), μ β - 1 - j.val ≤ t → c ⟨β, j⟩ = 0 := by
      intro t
      induction t with
      | zero =>
        intro j hj
        have := j.isLt
        omega
      | succ t ih =>
        intro j hj
        have hj_lt : j.val < μ β - 1 := j.isLt
        have hμβ_le : μ β ≤ d := hμ_le β
        have hj_le : j.val ≤ d - 2 := by omega
        let g : Polynomial ℝ :=
          ∏ γ ∈ Finset.univ.erase β, (Polynomial.X - Polynomial.C (u γ)) ^ (μ γ - 1)
        let q : Polynomial ℝ := (Polynomial.X - Polynomial.C (u β)) ^ j.val * g
        have hq_deg : q.natDegree ≤ d - 2 := by
          have hsum_erase :
              (∑ γ ∈ Finset.univ.erase β, (μ γ - 1)) + (μ β - 1) = d - r := by
            rw [Finset.sum_erase_add _ _ (Finset.mem_univ β), hsum_sub]
          have hdeg_g : g.natDegree ≤ ∑ γ ∈ Finset.univ.erase β, (μ γ - 1) :=
            natDegree_prod_X_sub_C_pow_le (Finset.univ.erase β) u (fun γ => μ γ - 1)
          have hdeg_pow : ((Polynomial.X - Polynomial.C (u β)) ^ j.val).natDegree ≤ j.val :=
            le_trans Polynomial.natDegree_pow_le (by simp)
          have hdeg_q : q.natDegree ≤ j.val + ∑ γ ∈ Finset.univ.erase β, (μ γ - 1) :=
            le_trans Polynomial.natDegree_mul_le (add_le_add hdeg_pow hdeg_g)
          omega
        have hzero : apolarEval (d - 2) q (∑ y : I, c y • b y) = 0 := by
          rw [hc]
          simp [apolarEval]
        rw [apolarEval_sum_smul] at hzero
        rw [Finset.sum_eq_single (⟨β, j⟩ : I)] at hzero
        · rw [apolarEval_X_sub_C_pow hj_le hq_deg (u β)] at hzero
          obtain ⟨h, heq, hev⟩ :=
            iterate_derivative_X_sub_C_pow_mul (u β) j.val g j.val le_rfl
          have hderiv_eval :
              (Polynomial.derivative^[j.val] q).eval (u β) =
                (j.val.descFactorial j.val : ℝ) * g.eval (u β) := by
            change (Polynomial.derivative^[j.val] ((Polynomial.X - Polynomial.C (u β)) ^ j.val * g)).eval (u β) = _
            rw [heq, Nat.sub_self, pow_zero, one_mul, hev]
          rw [hderiv_eval] at hzero
          have hne : ((-1 : ℝ) ^ j.val / ((d - 2).descFactorial j.val : ℝ)) *
              ((j.val.descFactorial j.val : ℝ) * g.eval (u β)) ≠ 0 := by
            refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
              (mul_ne_zero ?_ ?_)
            · exact_mod_cast (descFactorial_pos_of_le (d - 2) j.val hj_le).ne'
            · exact_mod_cast (descFactorial_pos_of_le j.val j.val le_rfl).ne'
            · dsimp only [g]
              rw [Polynomial.eval_prod]
              refine Finset.prod_ne_zero_iff.mpr (fun γ hγ => ?_)
              have hγ_ne : γ ≠ β := (Finset.mem_erase.mp hγ).1
              rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
              exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hγ_ne (hu.injective h.symm)))
          exact (mul_eq_zero.mp hzero).resolve_right hne
        · intro y _ hy
          rcases y with ⟨α, i⟩
          have hi_lt : i.val < μ α - 1 := i.isLt
          have hμα_le : μ α ≤ d := hμ_le α
          have hi_le : i.val ≤ d - 2 := by omega
          by_cases hα : α = β
          · subst hα
            have hij : i ≠ j := fun h => hy (by rw [h])
            have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            rcases lt_or_gt_of_ne hval_ne with hlt | hgt
            · rw [apolarEval_X_sub_C_pow hi_le hq_deg (u α)]
              obtain ⟨h, heq, _⟩ :=
                iterate_derivative_X_sub_C_pow_mul (u α) j.val g i.val (by omega)
              have hderiv_zero : (Polynomial.derivative^[i.val] q).eval (u α) = 0 := by
                change (Polynomial.derivative^[i.val] ((Polynomial.X - Polynomial.C (u α)) ^ j.val * g)).eval (u α) = 0
                rw [heq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]
              rw [hderiv_zero, mul_zero, mul_zero]
            · rw [ih i (by omega), zero_mul]
          · rw [apolarEval_X_sub_C_pow hi_le hq_deg (u α)]
            have hα_mem : α ∈ Finset.univ.erase β :=
              Finset.mem_erase.mpr ⟨hα, Finset.mem_univ α⟩
            have hq_fac : q = (Polynomial.X - Polynomial.C (u α)) ^ (μ α - 1) *
                ((Polynomial.X - Polynomial.C (u β)) ^ j.val *
                  ∏ γ ∈ (Finset.univ.erase β).erase α,
                    (Polynomial.X - Polynomial.C (u γ)) ^ (μ γ - 1)) := by
              dsimp only [q, g]
              rw [← Finset.mul_prod_erase (Finset.univ.erase β)
                (fun γ => (Polynomial.X - Polynomial.C (u γ)) ^ (μ γ - 1)) hα_mem]
              ring
            obtain ⟨h, heq, _⟩ :=
              iterate_derivative_X_sub_C_pow_mul (u α) (μ α - 1)
                ((Polynomial.X - Polynomial.C (u β)) ^ j.val *
                  ∏ γ ∈ (Finset.univ.erase β).erase α,
                    (Polynomial.X - Polynomial.C (u γ)) ^ (μ γ - 1)) i.val (by omega)
            have hderiv_zero : (Polynomial.derivative^[i.val] q).eval (u α) = 0 := by
              rw [hq_fac, heq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]
            rw [hderiv_zero, mul_zero, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
    exact hdown (μ β - 1) j0 (by omega)
  let eI : Fin (d - r) ≃ I := (finCongr hcard_I.symm).trans (Fintype.equivFin I).symm
  let Φ : (Fin (d - r) → ℝ) →ₗ[ℝ] prop32Subspace d u μ :=
    { toFun := fun c =>
        ⟨∑ k : Fin (d - r), c k • b (eI k),
          Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hb_mem (eI k)))⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        apply Subtype.ext
        simp [mul_smul, Finset.smul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ hΦ
    have hsub0 : Φ (c₁ - c₂) = 0 := by
      rw [map_sub, hΦ, sub_self]
    have hsum_fin : ∑ k : Fin (d - r), (c₁ - c₂) k • b (eI k) = 0 :=
      congr_arg Subtype.val hsub0
    have hsum_I : ∑ x : I, (c₁ - c₂) (eI.symm x) • b x = 0 := by
      have hcomp : ∑ k : Fin (d - r), (c₁ - c₂) (eI.symm (eI k)) • b (eI k) =
          ∑ x : I, (c₁ - c₂) (eI.symm x) • b x :=
        Equiv.sum_comp eI (fun x => (c₁ - c₂) (eI.symm x) • b x)
      rw [← hcomp]
      simpa only [Equiv.symm_apply_apply] using hsum_fin
    have hzero := h_indep (fun x => (c₁ - c₂) (eI.symm x)) hsum_I
    funext k
    have hk := hzero (eI k)
    rw [Equiv.symm_apply_apply, Pi.sub_apply, sub_eq_zero] at hk
    exact hk
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨p, hp⟩
    rw [← hspan_eq] at hp
    have hex : ∃ c : Fin (d - r) → ℝ, ∑ k : Fin (d - r), c k • b (eI k) = p := by
      refine Submodule.span_induction (p := fun q _ =>
        ∃ c : Fin (d - r) → ℝ, ∑ k : Fin (d - r), c k • b (eI k) = q) ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨x, rfl⟩
        refine ⟨fun k => if k = eI.symm x then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single (eI.symm x)]
        · simp
        · intro k _ hk; simp [hk]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
      · rintro a x _ ⟨c, rfl⟩
        exact ⟨fun k => a * c k, by simp [mul_smul, ← Finset.smul_sum]⟩
    obtain ⟨c, hc⟩ := hex
    exact ⟨c, Subtype.ext hc⟩
  let e : (Fin (d - r) → ℝ) ≃ₗ[ℝ] prop32Subspace d u μ :=
    LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  rw [← e.finrank_eq]
  simp

end BLS082
