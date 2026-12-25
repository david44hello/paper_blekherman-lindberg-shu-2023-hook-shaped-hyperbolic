/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BLS082.Defs.Hyperbolic
public import BLS082.Proofs.SzegoAndBezoutian
public import BLS082.Proofs.ApolarityAndRP1Rolle
public import BLS082.Proofs.ElementaryAndSzego
public import BLS082.Proofs.TwoBlockAndCounterexamples

/-!
# Main Theorems: Resolution of Conjecture 2.1, Smoothness, Bézoutian, and Non-Extendability (Lane A)

Proofs of Theorem 1.1 (full-degree Conjecture 2.1 + hook-shaped equivalence + degree-losing
classification), Theorem 1.3 (root simplicity, real projective smoothness, exact `0`-multiplicity,
strict interlacing, and slice-wise PSD Bézoutian decomposition), and Theorem 1.4.
-/

public section

namespace BLS082

open Polynomial Filter Topology

/-! ### Section 1: Algebraic Helpers for `polyZeroSum`, `diagOp`, `TgOp`, `g0Minus`, and Roots -/

private lemma polyZeroSum_iff {m : ℕ} (_hm : 1 ≤ m) {f : Polynomial ℝ} :
    f ∈ polyZeroSum m ↔ f.natDegree ≤ m ∧ f.coeff (m - 1) = 0 := by
  change (f ∈ Polynomial.degreeLT ℝ (m + 1) ∧ f ∈ LinearMap.ker (Polynomial.lcoeff ℝ (m - 1))) ↔ _
  rw [Polynomial.mem_degreeLT, LinearMap.mem_ker, Polynomial.lcoeff_apply]
  constructor
  · rintro ⟨hdeg, hc⟩
    refine ⟨?_, hc⟩
    by_cases hf0 : f = 0
    · simp [hf0]
    · rw [Polynomial.degree_eq_natDegree hf0] at hdeg
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hdeg)
  · rintro ⟨hdeg, hc⟩
    refine ⟨?_, hc⟩
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (by omega : f.natDegree < m + 1))

private lemma diagOp_coeff {n d : ℕ} (γ : ℕ → ℝ) (f : Polynomial ℝ) (m : ℕ) :
    (diagOp n d γ f).coeff m =
      if m ≤ d then
        if d - m = 1 then 0 else γ (d - m) * f.coeff (n - (d - m))
      else 0 := by
  unfold diagOp
  rw [Polynomial.finsetSum_coeff]
  by_cases hmd : m ≤ d
  · rw [ite_eq_left hmd, Finset.sum_eq_single (d - m)]
    · by_cases h1 : d - m = 1
      · simp [h1]
      · rw [ite_eq_right h1, ite_eq_right h1, Polynomial.coeff_C_mul_X_pow,
          ite_eq_left (Nat.sub_sub_self hmd).symm]
    · intro k hk hkne
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      split_ifs with hk1
      · simp
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [ite_eq_right hmd]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with hk1
    · simp
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

private lemma diagOp_natDegree_le (n d : ℕ) (γ : ℕ → ℝ) (f : Polynomial ℝ) :
    (diagOp n d γ f).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [diagOp_coeff, ite_eq_right (by omega)]

private lemma diagOp_mem_polyZeroSum {n d : ℕ} (hd : 1 ≤ d) (γ : ℕ → ℝ) (f : Polynomial ℝ) :
    diagOp n d γ f ∈ polyZeroSum d := by
  rw [polyZeroSum_iff hd]
  refine ⟨diagOp_natDegree_le n d γ f, ?_⟩
  rw [diagOp_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]

private lemma TgOp_coeff {n d : ℕ} (g h : Polynomial ℝ) (m : ℕ) :
    (TgOp n d g h).coeff m =
      if m ≤ d then
        if d - m = 1 then 0
        else (Nat.choose d (d - m) : ℝ) * normCoeff d g (d - m) * normCoeff n h (d - m) /
          (1 - ((d - m : ℕ) : ℝ))
      else 0 := by
  unfold TgOp
  rw [Polynomial.finsetSum_coeff]
  by_cases hmd : m ≤ d
  · rw [ite_eq_left hmd, Finset.sum_eq_single (d - m)]
    · by_cases h1 : d - m = 1
      · simp [h1]
      · rw [ite_eq_right h1, ite_eq_right h1, Polynomial.coeff_C_mul_X_pow,
          ite_eq_left (Nat.sub_sub_self hmd).symm]
    · intro k hk hkne
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      split_ifs with hk1
      · simp
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [ite_eq_right hmd]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with hk1
    · simp
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

private lemma TgOp_natDegree_le (n d : ℕ) (g h : Polynomial ℝ) :
    (TgOp n d g h).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [TgOp_coeff, ite_eq_right (by omega)]

private lemma TgOp_mem_polyZeroSum {n d : ℕ} (hd : 1 ≤ d) (g h : Polynomial ℝ) :
    TgOp n d g h ∈ polyZeroSum d := by
  rw [polyZeroSum_iff hd]
  refine ⟨TgOp_natDegree_le n d g h, ?_⟩
  rw [TgOp_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]

private lemma coeff_comp_C_mul_X (p : Polynomial ℝ) (a : ℝ) (m : ℕ) :
    (p.comp (C a * X)).coeff m = p.coeff m * a ^ m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]; ring
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma coeff_comp_neg_X (p : Polynomial ℝ) (m : ℕ) :
    (p.comp (-X)).coeff m = (-1 : ℝ) ^ m * p.coeff m := by
  rw [show (-X : Polynomial ℝ) = C (-1) * X by simp, coeff_comp_C_mul_X]
  ring

private lemma g0Minus_eq_comp_neg {n : ℕ} (hn : 1 ≤ n) :
    g0Minus n = C ((-1 : ℝ) ^ n) * (g0Plus n).comp (-X) := by
  unfold g0Minus g0Plus
  rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
  have h1 : (-X - C ((n : ℝ) - 1) : Polynomial ℝ) = C (-1) * (X + C ((n : ℝ) - 1)) := by
    simp only [map_neg, map_one]; ring
  have h2 : (-X + 1 : Polynomial ℝ) ^ (n - 1) = C ((-1 : ℝ) ^ (n - 1)) * (X - 1) ^ (n - 1) := by
    have : (-X + 1 : Polynomial ℝ) = C (-1) * (X - 1) := by simp only [map_neg, map_one]; ring
    rw [this, mul_pow, ← map_pow]
  rw [h1, h2]
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) * (-1 : ℝ) ^ (n - 1) = 1 := by
    calc (-1 : ℝ) ^ n * (-1 : ℝ) * (-1 : ℝ) ^ (n - 1)
        = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ 1 * (-1 : ℝ) ^ (n - 1)) := by ring
      _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ n := by rw [← pow_add, show 1 + (n - 1) = n by omega]
      _ = ((-1 : ℝ) * (-1 : ℝ)) ^ n := (mul_pow _ _ _).symm
      _ = 1 := by norm_num
  calc (X + C ((n : ℝ) - 1)) * (X - 1) ^ (n - 1)
      = C 1 * ((X + C ((n : ℝ) - 1)) * (X - 1) ^ (n - 1)) := by simp
    _ = C ((-1 : ℝ) ^ n * (-1 : ℝ) * (-1 : ℝ) ^ (n - 1)) *
          ((X + C ((n : ℝ) - 1)) * (X - 1) ^ (n - 1)) := by rw [hpow]
    _ = C ((-1 : ℝ) ^ n) * (C (-1) * (X + C ((n : ℝ) - 1)) *
          (C ((-1 : ℝ) ^ (n - 1)) * (X - 1) ^ (n - 1))) := by simp only [map_mul]; ring

private lemma g0Plus_coeff {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (g0Plus n).coeff (n - k) = (1 - (k : ℝ)) * (Nat.choose n k : ℝ) := by
  have h := normCoeff_g0Plus hn hkn
  unfold normCoeff at h
  have hch : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  exact (div_eq_iff hch).mp h

private lemma g0Minus_coeff {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (g0Minus n).coeff (n - k) = (-1 : ℝ) ^ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ) := by
  rw [g0Minus_eq_comp_neg hn, Polynomial.coeff_C_mul, coeff_comp_neg_X, g0Plus_coeff hn hkn]
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := by
    rw [← pow_add, show n + (n - k) = k + 2 * (n - k) by omega, pow_add, pow_mul]; norm_num
  calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (n - k) * ((1 - (k : ℝ)) * (Nat.choose n k : ℝ)))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k)) * (1 - (k : ℝ)) * (Nat.choose n k : ℝ) := by ring
    _ = (-1 : ℝ) ^ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ) := by rw [hpow]

private lemma g0Minus_natDegree_le {n : ℕ} (hn : 1 ≤ n) : (g0Minus n).natDegree ≤ n := by
  unfold g0Minus
  calc ((X + C ((n : ℝ) - 1)) * (X - 1) ^ (n - 1)).natDegree
      ≤ (X + C ((n : ℝ) - 1)).natDegree + ((X - 1 : Polynomial ℝ) ^ (n - 1)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 1 + (n - 1) := by
        have h1 : (X + C ((n : ℝ) - 1) : Polynomial ℝ).natDegree ≤ 1 := by
          rw [Polynomial.natDegree_X_add_C]
        have h2 : ((X - 1 : Polynomial ℝ) ^ (n - 1)).natDegree ≤ n - 1 := by
          rw [Polynomial.natDegree_pow, show (X - 1 : Polynomial ℝ) = X - C 1 by simp,
            Polynomial.natDegree_X_sub_C, mul_one]
        omega
    _ = n := by omega

private lemma g0Minus_mem_polyZeroSum {n : ℕ} (hn : 1 ≤ n) : g0Minus n ∈ polyZeroSum n := by
  rw [polyZeroSum_iff hn]
  refine ⟨g0Minus_natDegree_le hn, ?_⟩
  simpa using g0Minus_coeff hn (by omega : 1 ≤ n)

private lemma g0Minus_isRealRooted (n : ℕ) : IsRealRooted (g0Minus n) := by
  unfold g0Minus
  exact isRealRooted_mul (isRealRooted_X_add_C _)
    (isRealRooted_pow (by simpa using isRealRooted_X_sub_C 1) _)

private lemma roots_C_mul {c : ℝ} (hc : c ≠ 0) (p : Polynomial ℝ) :
    (C c * p).roots = p.roots := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.roots_C_mul p hc]

private lemma roots_comp_C_mul_X {a : ℝ} (ha : a ≠ 0) (p : Polynomial ℝ) :
    (p.comp (C a * X)).roots = p.roots.map (fun r => r / a) := by
  by_cases hp : p = 0
  · simp [hp]
  have hcomp_ne : p.comp (C a * X) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.comp (C a⁻¹ * X)) h0
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, Polynomial.comp_X,
      Polynomial.zero_comp] at h1
    exact hp h1
  ext x
  rw [Polynomial.count_roots, Multiset.count_map]
  have hfilter : (p.roots.filter (fun r => x = r / a)) =
      p.roots.filter (fun r => a * x = r) := by
    refine Multiset.filter_congr fun r _ => ?_
    constructor <;> intro h
    · rw [h, mul_div_cancel₀ _ ha]
    · rw [← h, mul_div_cancel_left₀ _ ha]
  rw [hfilter, ← Multiset.count_eq_card_filter_eq, Polynomial.count_roots]
  have hdvd_iff : ∀ k : ℕ, (X - C x) ^ k ∣ p.comp (C a * X) ↔ (X - C (a * x)) ^ k ∣ p := by
    intro k
    constructor
    · rintro ⟨q, hq⟩
      have h1 := congrArg (fun f => f.comp (C a⁻¹ * X)) hq
      rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, Polynomial.comp_X] at h1
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp] at h1
      have hlin : C a⁻¹ * X - C x = C a⁻¹ * (X - C (a * x)) := by
        rw [mul_sub, ← map_mul, inv_mul_cancel_left₀ ha]
      rw [hlin, mul_pow, mul_assoc] at h1
      exact ⟨C a⁻¹ ^ k * q.comp (C a⁻¹ * X), by rw [h1]; ring⟩
    · rintro ⟨q, hq⟩
      have h1 := congrArg (fun f => f.comp (C a * X)) hq
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp] at h1
      have hlin : C a * X - C (a * x) = C a * (X - C x) := by rw [mul_sub, map_mul]
      rw [hlin, mul_pow, mul_assoc] at h1
      exact ⟨C a ^ k * q.comp (C a * X), by rw [h1]; ring⟩
  apply le_antisymm
  · rw [Polynomial.le_rootMultiplicity_iff hp]
    exact (hdvd_iff _).mp ((Polynomial.le_rootMultiplicity_iff hcomp_ne).mp le_rfl)
  · rw [Polynomial.le_rootMultiplicity_iff hcomp_ne]
    exact (hdvd_iff _).mpr ((Polynomial.le_rootMultiplicity_iff hp).mp le_rfl)

private lemma roots_comp_neg_X (p : Polynomial ℝ) :
    (p.comp (-X)).roots = p.roots.map Neg.neg := by
  have h := roots_comp_C_mul_X (by norm_num : (-1 : ℝ) ≠ 0) p
  have h1 : (C (-1) * X : Polynomial ℝ) = -X := by simp
  rw [h1] at h
  rw [h]
  congr 1
  ext r
  ring

private lemma multiset_card_filter_add_not {α : Type*} (s : Multiset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  rw [← Multiset.card_add, Multiset.filter_add_not]

private lemma no_pos_roots_of_same_sign_coeffs {p : Polynomial ℝ} (hp : p ≠ 0)
    (σ : ℝ) (hσ : σ ≠ 0) (hsign : ∀ k, 0 ≤ σ * p.coeff k) :
    ∀ r ∈ p.roots, r ≤ 0 := by
  intro r hr
  by_contra hgt
  have hrpos : 0 < r := not_le.mp hgt
  have hne : ∃ k₀, p.coeff k₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hp (Polynomial.ext hall)
  obtain ⟨k₀, hk₀⟩ := hne
  have hk₀_le : k₀ ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hk₀
  have hpos : 0 < σ * p.eval r := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_pos' ?_ ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le), ?_⟩
    · intro k _
      rw [← mul_assoc]
      exact mul_nonneg (hsign k) (pow_nonneg hrpos.le k)
    · rw [← mul_assoc]
      have hsp : 0 < σ * p.coeff k₀ :=
        lt_of_le_of_ne (hsign k₀) (mul_ne_zero hσ hk₀).symm
      exact mul_pos hsp (pow_pos hrpos k₀)
  have hev : p.eval r = 0 := (Polynomial.mem_roots hp).mp hr
  rw [hev, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma esymm_one_eval {d : ℕ} (x : Fin d → ℝ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin d) ℝ 1) = ∑ i : Fin d, x i := by
  rw [esymm_eval_eq_sum_prod]
  refine Finset.sum_bij
    (fun s hs => (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2).choose)
    (fun _ _ => Finset.mem_univ _)
    (fun s₁ hs₁ s₂ hs₂ h => by
      have h1' := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs₁).2).choose_spec
      have h2' := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs₂).2).choose_spec
      rw [h1', h2', h])
    (fun j _ => ⟨{j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton j⟩, by
      have hspec := (Finset.card_eq_one.mp (Finset.card_singleton j)).choose_spec
      exact (Finset.singleton_injective hspec).symm⟩)
    (fun s hs => by
      have hspec := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2).choose_spec
      conv_lhs => rw [hspec]
      simp)

private lemma list_prod_eq_fin_prod {α : Type*} [CommMonoid α] (xs : List α) :
    xs.prod = ∏ i : Fin xs.length, xs.get i := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.prod_cons, ih]
    exact (Fin.prod_univ_succ (fun i : Fin (xs.length + 1) => (a :: xs).get i)).symm

private lemma list_sum_eq_fin_sum {α : Type*} [AddCommMonoid α] (xs : List α) :
    xs.sum = ∑ i : Fin xs.length, xs.get i := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => (a :: xs).get i)).symm

private lemma real_rooted_eq_leadingCoeff_mul_rootPoly {d : ℕ} {g : Polynomial ℝ}
    (hdeg : g.natDegree = d) (hR : IsRealRooted g) :
    ∃ x : Fin d → ℝ,
      g = C g.leadingCoeff * rootPoly x ∧
      (∀ i : Fin d, x i ∈ g.roots) ∧
      (∀ r ∈ g.roots, ∃ i : Fin d, x i = r) ∧
      ∑ i : Fin d, x i = g.roots.sum := by
  have hcard : g.roots.card = d := by rw [isRealRooted_iff_card_roots.mp hR, hdeg]
  let l := g.roots.toList
  have hl_len : l.length = d := by simp [l, hcard]
  let x : Fin d → ℝ := fun i => l.get ⟨i.val, by omega⟩
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · have hsplit := isRealRooted_eq_C_mul_prod_roots hR
    conv_lhs => rw [hsplit]
    congr 1
    have h1 : (g.roots.map (fun r => X - C r)).prod = (l.map (fun r => X - C r)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [h1, list_prod_eq_fin_prod]
    unfold rootPoly
    refine Finset.prod_bij (fun i _ => ⟨i.val, by simpa [hl_len] using i.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by simp [hl_len]⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by simp [x])
  · intro i; exact Multiset.mem_toList.mp (List.get_mem l ⟨i.val, by omega⟩)
  · intro r hr
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hr)
    exact ⟨⟨idx.val, by rw [← hl_len]; exact idx.isLt⟩, rfl⟩
  · rw [← Multiset.coe_toList g.roots, Multiset.sum_coe, list_sum_eq_fin_sum]
    refine Finset.sum_bij (fun i _ => ⟨i.val, by simp [hcard]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by simpa [l, hcard] using j.isLt⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => rfl)

private lemma all_roots_zero_of_coeff_sub1_sub2_zero {d : ℕ} (hd : 2 ≤ d)
    {g : Polynomial ℝ} (hdeg : g.natDegree = d) (hR : IsRealRooted g)
    (hc1 : g.coeff (d - 1) = 0) (hc2 : g.coeff (d - 2) = 0) :
    ∀ r ∈ g.roots, r = 0 := by
  have hg_ne : g ≠ 0 := by intro h0; rw [h0] at hdeg; simp at hdeg; omega
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  obtain ⟨x, hfac, _, hmem_x, _⟩ := real_rooted_eq_leadingCoeff_mul_rootPoly hdeg hR
  have hsum : ∑ i : Fin d, x i = 0 := by
    have h1 := congrArg (fun p => p.coeff (d - 1)) hfac
    rw [hc1, Polynomial.coeff_C_mul, rootPoly_coeff_eq_esymm x (by omega : 1 ≤ d), esymm_one_eval] at h1
    rcases mul_eq_zero.mp h1.symm with h0 | h0
    · exact absurd h0 hlc
    · linarith
  have hes2 : MvPolynomial.eval x (MvPolynomial.esymm (Fin d) ℝ 2) = 0 := by
    have h2 := congrArg (fun p => p.coeff (d - 2)) hfac
    rw [hc2, Polynomial.coeff_C_mul, rootPoly_coeff_eq_esymm x hd] at h2
    rcases mul_eq_zero.mp h2.symm with h0 | h0
    · exact absurd h0 hlc
    · norm_num at h0; exact h0
  have hsum_sq : ∑ i : Fin d, (x i) ^ 2 = 0 := by
    have hsq_id : (∑ i : Fin d, x i) ^ 2 =
        (∑ i : Fin d, (x i) ^ 2) + 2 * MvPolynomial.eval x (MvPolynomial.esymm (Fin d) ℝ 2) := by
      rw [sq, Finset.sum_mul, esymm_eval_eq_sum_prod]
      let U : Finset (Fin d × Fin d) := Finset.univ ×ˢ Finset.univ
      have hpair : ∑ i : Fin d, ∑ j : Fin d, x i * x j =
          (∑ i : Fin d, (x i) ^ 2) +
          ∑ p ∈ U.filter (fun p => p.1 ≠ p.2), x p.1 * x p.2 := by
        rw [← Finset.sum_product']
        have hunion : U = U.filter (fun p => p.1 = p.2) ∪ U.filter (fun p => p.1 ≠ p.2) := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun hp => (em (p.1 = p.2)).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩),
            fun h => h.elim And.left And.left⟩
        have hdisj : Disjoint (U.filter (fun p => p.1 = p.2)) (U.filter (fun p => p.1 ≠ p.2)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        change ∑ p ∈ U, x p.1 * x p.2 = _
        conv_lhs => rw [hunion]
        rw [Finset.sum_union hdisj]
        congr 1
        refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by
            rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h]))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, rfl⟩)
          (fun p hp => by rw [(Finset.mem_filter.mp hp).2, sq])
      have h2e2 : ∑ p ∈ U.filter (fun p => p.1 ≠ p.2), x p.1 * x p.2 =
          2 * ∑ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)), ∏ i ∈ s, x i := by
        have hsplit : U.filter (fun p => p.1 ≠ p.2) =
            U.filter (fun p => p.1 < p.2) ∪ U.filter (fun p => p.2 < p.1) := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hp, hne⟩
            exact (lt_or_gt_of_ne hne).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩)
          · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
            · exact ⟨hp, h.ne⟩
            · exact ⟨hp, h.ne'⟩
        have hdisj : Disjoint (U.filter (fun p => p.1 < p.2)) (U.filter (fun p => p.2 < p.1)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hlt_eq : ∑ p ∈ U.filter (fun p => p.1 < p.2), x p.1 * x p.2 =
            ∑ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)), ∏ i ∈ s, x i := by
          refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin d)))
            (fun p hp => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩)
            (fun p₁ hp₁ p₂ hp₂ h => by
              have h1lt : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
              have h2lt : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
              have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := h ▸ Finset.mem_insert_self _ _
              have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
              rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
              · exact absurd (h11.trans h21.symm) h1lt.ne
              · exact Prod.ext h11 h22
              · exact absurd (lt_trans h1lt (h21 ▸ h12 ▸ h2lt)) (lt_irrefl _)
              · exact absurd (h12.trans h22.symm) h1lt.ne)
            (fun s hs => by
              obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
              rcases lt_or_gt_of_ne hab with hlt | hgt
              · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩, rfl⟩
              · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt⟩, Finset.pair_comm b a⟩)
            (fun p hp => (Finset.prod_pair (Finset.mem_filter.mp hp).2.ne).symm)
        have hgt_eq : ∑ p ∈ U.filter (fun p => p.2 < p.1), x p.1 * x p.2 =
            ∑ p ∈ U.filter (fun p => p.1 < p.2), x p.1 * x p.2 := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1))
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              (Finset.mem_filter.mp hp).2⟩)
            (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              (Finset.mem_filter.mp hp).2⟩, rfl⟩)
            (fun p _ => mul_comm _ _)
        rw [hsplit, Finset.sum_union hdisj, hgt_eq, hlt_eq, two_mul]
      have hmul : ∑ i : Fin d, x i * ∑ j : Fin d, x j = ∑ i : Fin d, ∑ j : Fin d, x i * x j :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hmul, hpair, h2e2]
    rw [hsum, hes2] at hsq_id
    linarith
  have hx0 : ∀ i : Fin d, x i = 0 := fun i => by
    have hle : (x i) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    rw [hsum_sq] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  intro r hr
  obtain ⟨i, rfl⟩ := hmem_x r hr
  exact hx0 i

private lemma rootPoly_snoc_sum_zero {d : ℕ} (hd : 2 ≤ d) (r : Fin (d - 1) → ℝ) :
    let y : Fin d → ℝ := fun j =>
      if hj : j.val < d - 1 then r ⟨j.val, hj⟩ else -(∑ i : Fin (d - 1), r i)
    (∑ j : Fin d, y j = 0) ∧
    (X + C (∑ i : Fin (d - 1), r i)) * ∏ i : Fin (d - 1), (X - C (r i)) = rootPoly y := by
  intro y
  let lastIdx : Fin d := ⟨d - 1, by omega⟩
  have hlast : lastIdx ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  have hlt_erase : ∀ j ∈ Finset.univ.erase lastIdx, j.val < d - 1 := fun j hj => by
    have hne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
    have hval : j.val ≠ d - 1 := fun h => hne (Fin.ext h)
    have := j.isLt; omega
  constructor
  · rw [← Finset.add_sum_erase _ _ hlast]
    have hrest : ∑ j ∈ Finset.univ.erase lastIdx, y j = ∑ i : Fin (d - 1), r i := by
      refine Finset.sum_bij (fun j hj => ⟨j.val, hlt_erase j hj⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by omega⟩,
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [lastIdx] at this; omega,
            Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => by simp [y, hlt_erase j hj])
    rw [hrest]; simp [y, lastIdx]
  · unfold rootPoly
    rw [← Finset.mul_prod_erase _ _ hlast]
    congr 1
    · simp [y, lastIdx]
    · symm
      refine Finset.prod_bij (fun j hj => ⟨j.val, hlt_erase j hj⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by omega⟩,
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [lastIdx] at this; omega,
            Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => by simp [y, hlt_erase j hj])

private lemma inHPlus_of_monic_nonneg_roots {d : ℕ} (hd : 2 ≤ d) {g : Polynomial ℝ}
    (hzs : g ∈ polyZeroSum d) (hmon : g.Monic) (hdeg : g.natDegree = d)
    (hR : IsRealRooted g) (hge : d - 1 ≤ (g.roots.filter (fun r => 0 ≤ r)).card) :
    InHPlus d g := by
  refine ⟨hzs, hmon, hdeg, ?_⟩
  have hcard : g.roots.card = d := by rw [isRealRooted_iff_card_roots.mp hR, hdeg]
  let lpos := (g.roots.filter (fun r => 0 ≤ r)).toList
  have hlpos_len : d - 1 ≤ lpos.length := by simpa [lpos] using hge
  let r : Fin (d - 1) → ℝ := fun i => lpos.get ⟨i.val, by omega⟩
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i =>
    (Multiset.mem_filter.mp (Multiset.mem_toList.mp (List.get_mem lpos ⟨i.val, by omega⟩))).2
  let M : Multiset ℝ := Multiset.ofList (lpos.take (d - 1))
  have hM_le : M ≤ g.roots := by
    calc M ≤ Multiset.ofList lpos :=
          Multiset.coe_le.mpr (List.take_sublist (d - 1) lpos).subperm
      _ = g.roots.filter (fun r => 0 ≤ r) := Multiset.coe_toList _
      _ ≤ g.roots := Multiset.filter_le _ _
  have hM_card : M.card = d - 1 := by
    simp [M, List.length_take, Nat.min_eq_left hlpos_len]
  have hsub_card : (g.roots - M).card = 1 := by
    rw [Multiset.card_sub hM_le, hcard, hM_card]; omega
  obtain ⟨c, hc_eq⟩ := Multiset.card_eq_one.mp hsub_card
  have hroots_eq : g.roots = c ::ₘ M := by
    have := Multiset.sub_add_cancel hM_le
    rw [hc_eq, Multiset.singleton_add] at this
    exact this.symm
  have hM_prod : (M.map (fun a => X - C a)).prod = ∏ i : Fin (d - 1), (X - C (r i)) := by
    have h1 : (M.map (fun a => X - C a)).prod =
        ((lpos.take (d - 1)).map (fun a => X - C a)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe]
    rw [h1, list_prod_eq_fin_prod]
    have hlen : ((lpos.take (d - 1)).map (fun a => X - C a)).length = d - 1 := by
      simp [Nat.min_eq_left hlpos_len]
    refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by simp [r])
  have hg_fac : g = (X - C c) * ∏ i : Fin (d - 1), (X - C (r i)) := by
    have hsplit := isRealRooted_eq_C_mul_prod_roots hR
    rw [hmon.leadingCoeff, map_one, one_mul, hroots_eq, Multiset.map_cons, Multiset.prod_cons,
      hM_prod] at hsplit
    exact hsplit
  have hc_val : c = -(∑ i : Fin (d - 1), r i) := by
    let lastIdx : Fin d := ⟨d - 1, by omega⟩
    have hlast : lastIdx ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    have hlt_erase : ∀ j ∈ Finset.univ.erase lastIdx, j.val < d - 1 := fun j hj => by
      have hne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
      have hval : j.val ≠ d - 1 := fun h => hne (Fin.ext h)
      have := j.isLt; omega
    let y : Fin d → ℝ := fun j => if hj : j.val < d - 1 then r ⟨j.val, hj⟩ else c
    have hrootPoly_y : rootPoly y = (X - C c) * ∏ i : Fin (d - 1), (X - C (r i)) := by
      unfold rootPoly
      rw [← Finset.mul_prod_erase _ _ hlast]
      congr 1
      · simp [y, lastIdx]
      · refine Finset.prod_bij (fun j hj => ⟨j.val, hlt_erase j hj⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [lastIdx] at this; omega,
              Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [y, hlt_erase j hj])
    have hc1 : g.coeff (d - 1) = 0 := ((polyZeroSum_iff (by omega)).mp hzs).2
    rw [hg_fac, ← hrootPoly_y, rootPoly_coeff_eq_esymm y (by omega : 1 ≤ d), esymm_one_eval] at hc1
    have hsum_y : ∑ j : Fin d, y j = c + ∑ i : Fin (d - 1), r i := by
      rw [← Finset.add_sum_erase _ _ hlast]
      congr 1
      · simp [y, lastIdx]
      · refine Finset.sum_bij (fun j hj => ⟨j.val, hlt_erase j hj⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [lastIdx] at this; omega,
              Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [y, hlt_erase j hj])
    rw [hsum_y] at hc1
    norm_num at hc1
    linarith
  refine ⟨r, hr_nonneg, ?_⟩
  rw [hg_fac, hc_val, map_neg, sub_neg_eq_add]

private lemma normCoeff_iter_deriv {n d : ℕ} (_hd : 1 ≤ d) (hnd : d ≤ n) (h : Polynomial ℝ) :
    let htilde := C ((Nat.factorial d : ℝ) / (Nat.factorial n : ℝ)) * (derivative^[n - d] h)
    ∀ k ≤ d, normCoeff d htilde k = normCoeff n h k := by
  intro htilde k hkd
  have hcoeff_iter : ∀ (s : ℕ) (p : Polynomial ℝ) (m : ℕ),
      (derivative^[s] p).coeff m = (Nat.descFactorial (m + s) s : ℝ) * p.coeff (m + s) := by
    intro s
    induction s with
    | zero => intro p m; simp
    | succ s ih =>
      intro p m
      rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih,
        show m + 1 + s = m + (s + 1) by omega]
      have hdesc : Nat.descFactorial (m + (s + 1)) (s + 1) =
          (m + 1) * Nat.descFactorial (m + 1 + s) s := by
        rw [show m + (s + 1) = (m + 1) + s by omega, Nat.descFactorial_succ]
        have hsub : m + 1 + s - s = m + 1 := by omega
        rw [hsub, mul_comm]
      rw [show m + 1 + s = m + (s + 1) by omega] at hdesc
      push_cast [hdesc]
      ring
  unfold normCoeff htilde
  rw [Polynomial.coeff_C_mul, hcoeff_iter (n - d) h (d - k),
    show d - k + (n - d) = n - k by omega]
  have hch_d : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
  have hch_n : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (le_trans hkd hnd)).ne'
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfdk : (Nat.factorial (d - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdesc_fac : (Nat.descFactorial (n - k) (n - d) : ℝ) * (Nat.factorial (d - k) : ℝ) =
      (Nat.factorial (n - k) : ℝ) := by
    have hnat := Nat.factorial_mul_descFactorial (n := n - k) (k := n - d) (by omega : n - d ≤ n - k)
    rw [show n - k - (n - d) = d - k by omega] at hnat
    exact_mod_cast (mul_comm _ _).trans hnat
  have hch_d_eq : (Nat.choose d k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ) =
      (Nat.factorial d : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkd
  have hch_n_eq : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (le_trans hkd hnd)
  have hcomb : (Nat.factorial d : ℝ) * (Nat.descFactorial (n - k) (n - d) : ℝ) * (Nat.choose n k : ℝ) *
      (Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ) =
      (Nat.choose d k : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ) := by
    calc (Nat.factorial d : ℝ) * (Nat.descFactorial (n - k) (n - d) : ℝ) * (Nat.choose n k : ℝ) *
            (Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ)
        = (Nat.factorial d : ℝ) * ((Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) *
            ((Nat.descFactorial (n - k) (n - d) : ℝ) * (Nat.factorial (d - k) : ℝ))) := by ring
      _ = (Nat.factorial d : ℝ) * ((Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) *
            (Nat.factorial (n - k) : ℝ)) := by rw [hdesc_fac]
      _ = (Nat.factorial d : ℝ) * (Nat.factorial n : ℝ) := by rw [hch_n_eq]
      _ = ((Nat.choose d k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (d - k) : ℝ)) *
            (Nat.factorial n : ℝ) := by rw [hch_d_eq]
      _ = (Nat.choose d k : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial k : ℝ) *
            (Nat.factorial (d - k) : ℝ) := by ring
  have hcomb' : (Nat.factorial d : ℝ) * (Nat.descFactorial (n - k) (n - d) : ℝ) * (Nat.choose n k : ℝ) =
      (Nat.choose d k : ℝ) * (Nat.factorial n : ℝ) := by
    apply mul_right_cancel₀ (mul_ne_zero hfk hfdk)
    linear_combination hcomb
  rw [div_eq_div_iff hch_d hch_n]
  field_simp [hfn]
  linear_combination h.coeff (n - k) * hcomb'

/-! ### Section 2: Extendable Basepoint, Subsequence Extraction, and Homotopy Proof (`d ≥ 3`) -/

private lemma exists_root_Ioo_of_mul_neg {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hsign : p.eval a * p.eval b < 0) :
    ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign.ne) with ha | ha
  · have hb : 0 < p.eval b := by nlinarith
    obtain ⟨c, hc, hce⟩ := intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩
    exact ⟨c, hc, hce⟩
  · have hb : p.eval b < 0 := by nlinarith
    obtain ⟨c, hc, hce⟩ := intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩
    exact ⟨c, hc, hce⟩

private lemma exists_ext_basepoint {d : ℕ} (hd : 3 ≤ d) :
    ∃ g₀ : Polynomial ℝ, InIntHPlus d g₀ ∧ IsZeroSumPreserver d d (TgOp d d g₀) := by
  let f₀ : Polynomial ℝ := ∏ j : Fin d, (X - C ((j.val + 1 : ℕ) : ℝ))
  have hf₀_monic : f₀.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hf₀_deg : f₀.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  have hf₀_real : IsRealRooted f₀ :=
    isRealRooted_prod Finset.univ _ (fun _ _ => isRealRooted_X_sub_C _)
  have hf₀_pos : ∀ r ∈ f₀.roots, 0 ≤ r := by
    intro r hr
    have hev : f₀.eval r = 0 := (Polynomial.mem_roots hf₀_monic.ne_zero).mp hr
    simp only [f₀, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff] at hev
    obtain ⟨j, _, hj⟩ := hev
    have : r = ((j.val + 1 : ℕ) : ℝ) := sub_eq_zero.mp hj
    rw [this]; positivity
  let g₀ : Polynomial ℝ := f₀ - polarDeriv d f₀
  have hg₀_coeff : ∀ k ≤ d, g₀.coeff (d - k) = (1 - (k : ℝ)) * f₀.coeff (d - k) := by
    intro k hkd
    simp only [g₀, Polynomial.coeff_sub, polarDeriv_coeff]
    have : (d : ℝ) - ((d - k : ℕ) : ℝ) = (k : ℝ) := by rw [Nat.cast_sub hkd]; ring
    rw [this]; ring
  have hg₀_deg_le : g₀.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hf₀_deg.le ?_)
    exact le_trans (polarDeriv_natDegree_le (by omega) hf₀_deg.le) (Nat.sub_le d 1)
  have hg₀_top : g₀.coeff d = 1 := by
    have h := hg₀_coeff 0 (Nat.zero_le d)
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, one_mul] at h
    rw [h, ← hf₀_deg]
    exact hf₀_monic.leadingCoeff
  have hg₀_deg : g₀.natDegree = d :=
    le_antisymm hg₀_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hg₀_top]; exact one_ne_zero))
  have hg₀_monic : g₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg₀_deg, hg₀_top]
  have hg₀_zs : g₀ ∈ polyZeroSum d := by
    rw [polyZeroSum_iff (by omega)]
    exact ⟨hg₀_deg_le, by simpa using hg₀_coeff 1 (by omega)⟩
  have hTg₀_eq : ∀ h ∈ polyZeroSum d, TgOp d d g₀ h = szegoComp d f₀ h := by
    intro h hh
    have hh1 : h.coeff (d - 1) = 0 := ((polyZeroSum_iff (by omega)).mp hh).2
    ext m
    rw [TgOp_coeff]
    unfold szegoComp
    rw [Polynomial.finsetSum_coeff]
    by_cases hmd : m ≤ d
    · set k := d - m
      have hkm : d - k = m := Nat.sub_sub_self hmd
      have hkd : k ≤ d := Nat.sub_le d m
      rw [ite_eq_left hmd, Finset.sum_eq_single k]
      · by_cases h1 : k = 1
        · rw [ite_eq_left h1, Polynomial.coeff_C_mul_X_pow, ite_eq_left hkm.symm]
          unfold normCoeff
          rw [hkm, show m = d - 1 by omega, hh1, zero_div, mul_zero]
        · rw [ite_eq_right h1, Polynomial.coeff_C_mul_X_pow, ite_eq_left hkm.symm]
          unfold normCoeff
          rw [hg₀_coeff k hkd]
          have hden : 1 - (k : ℝ) ≠ 0 := by
            intro h0
            have : (k : ℝ) = (1 : ℕ) := by push_cast; linarith
            exact h1 (Nat.cast_injective this)
          field_simp [hden]
      · intro k' hk' hkne
        have hk'd : k' ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [ite_eq_right hmd]
      symm
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have hpres : IsZeroSumPreserver d d (TgOp d d g₀) := by
    intro h hh hhR
    refine ⟨TgOp_mem_polyZeroSum (by omega) g₀ h, ?_⟩
    rw [hTg₀_eq h hh]
    exact szego_composition hf₀_deg.le ((polyZeroSum_iff (by omega)).mp hh).1 hf₀_real hhR (Or.inl hf₀_pos)
  have hg₀_eval_pt : ∀ j : Fin d,
      0 < (-1 : ℝ) ^ (d - 1 - j.val) * g₀.eval ((j.val + 1 : ℕ) : ℝ) := by
    intro j
    set t : ℝ := ((j.val + 1 : ℕ) : ℝ)
    have ht_pos : 0 < t := by positivity
    have hf₀_eval : f₀.eval t = 0 := by
      simp only [f₀, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [t])
    have hg₀_ev : g₀.eval t = t * f₀.derivative.eval t := by
      simp only [g₀, polarDeriv, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, hf₀_eval]
      ring
    have hf₀_deriv : f₀.derivative.eval t = ∏ k ∈ Finset.univ.erase j, (t - ((k.val + 1 : ℕ) : ℝ)) := by
      have hfac : f₀ = (X - C t) * ∏ k ∈ Finset.univ.erase j, (X - C ((k.val + 1 : ℕ) : ℝ)) := by
        simpa [f₀, t] using (Finset.mul_prod_erase Finset.univ
          (fun k : Fin d => X - C ((k.val + 1 : ℕ) : ℝ)) (Finset.mem_univ j)).symm
      rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]
      simp
    rw [hg₀_ev, hf₀_deriv]
    let Slo := (Finset.univ.erase j).filter (fun k => k < j)
    let Shi := (Finset.univ.erase j).filter (fun k => j < k)
    have hunion : Finset.univ.erase j = Slo ∪ Shi := by
      ext k; simp only [Slo, Shi, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h => (lt_or_gt_of_ne h).elim (fun h' => Or.inl ⟨h, h'⟩) (fun h' => Or.inr ⟨h, h'⟩),
        fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint Slo Shi := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2) (lt_irrefl k)
    have hShi_card : Shi.card = d - 1 - j.val := by
      have hbij : Shi.card = (Finset.Ioo j.val d).card := by
        refine Finset.card_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
          (fun k₁ _ k₂ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, (Finset.mem_Ioo.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by
              intro h; exact (Finset.mem_Ioo.mp hm).1.ne' (congrArg Fin.val h), Finset.mem_univ _⟩,
              (Finset.mem_Ioo.mp hm).1⟩, rfl⟩)
      rw [hbij, Nat.card_Ioo]; omega
    rw [hunion, Finset.prod_union hdisj, ← hShi_card,
      show (-1 : ℝ) ^ Shi.card = ∏ _k ∈ Shi, (-1 : ℝ) by simp]
    have hrearr : (∏ _k ∈ Shi, (-1 : ℝ)) * (t * ((∏ k ∈ Slo, (t - ((k.val + 1 : ℕ) : ℝ))) *
        (∏ k ∈ Shi, (t - ((k.val + 1 : ℕ) : ℝ))))) =
        t * (∏ k ∈ Slo, (t - ((k.val + 1 : ℕ) : ℝ))) *
          (∏ k ∈ Shi, -((t - ((k.val + 1 : ℕ) : ℝ)))) := by
      have hneg : (∏ _k ∈ Shi, (-1 : ℝ)) * (∏ k ∈ Shi, (t - ((k.val + 1 : ℕ) : ℝ))) =
          ∏ k ∈ Shi, -(t - ((k.val + 1 : ℕ) : ℝ)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ => by ring
      rw [← hneg]; ring
    rw [hrearr]
    refine mul_pos (mul_pos ht_pos (Finset.prod_pos fun k hk => ?_)) (Finset.prod_pos fun k hk => ?_)
    · have hkj : k.val < j.val := (Finset.mem_filter.mp hk).2
      have hlt : ((k.val + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k.val + 1 < j.val + 1)
      linarith
    · have hjk : j.val < k.val := (Finset.mem_filter.mp hk).2
      have hlt : ((j.val + 1 : ℕ) : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.val + 1 < k.val + 1)
      linarith
  have hex_root : ∀ m : Fin (d - 1),
      ∃ c ∈ Set.Ioo ((m.val + 1 : ℕ) : ℝ) ((m.val + 2 : ℕ) : ℝ), g₀.eval c = 0 := by
    intro m
    have h1 := hg₀_eval_pt ⟨m.val, by omega⟩
    have h2 := hg₀_eval_pt ⟨m.val + 1, by omega⟩
    have hprod_pos : 0 < ((-1 : ℝ) ^ (d - 1 - m.val) * g₀.eval ((m.val + 1 : ℕ) : ℝ)) *
        ((-1 : ℝ) ^ (d - 1 - (m.val + 1)) * g₀.eval ((m.val + 2 : ℕ) : ℝ)) :=
      mul_pos h1 h2
    have hpow : (-1 : ℝ) ^ (d - 1 - m.val) * (-1 : ℝ) ^ (d - 1 - (m.val + 1)) = -1 := by
      rw [← pow_add, show d - 1 - m.val + (d - 1 - (m.val + 1)) = 2 * (d - 2 - m.val) + 1 by omega,
        pow_add, pow_mul]; norm_num
    have hneg : g₀.eval ((m.val + 1 : ℕ) : ℝ) * g₀.eval ((m.val + 2 : ℕ) : ℝ) < 0 := by
      have heq : ((-1 : ℝ) ^ (d - 1 - m.val) * g₀.eval ((m.val + 1 : ℕ) : ℝ)) *
          ((-1 : ℝ) ^ (d - 1 - (m.val + 1)) * g₀.eval ((m.val + 2 : ℕ) : ℝ)) =
          -(g₀.eval ((m.val + 1 : ℕ) : ℝ) * g₀.eval ((m.val + 2 : ℕ) : ℝ)) := by
        calc _ = ((-1 : ℝ) ^ (d - 1 - m.val) * (-1 : ℝ) ^ (d - 1 - (m.val + 1))) *
              (g₀.eval ((m.val + 1 : ℕ) : ℝ) * g₀.eval ((m.val + 2 : ℕ) : ℝ)) := by ring
          _ = _ := by rw [hpow]; ring
      linarith
    exact exists_root_Ioo_of_mul_neg (by exact_mod_cast (by omega : m.val + 1 < m.val + 2)) hneg
  choose u hu_mem hu_root using hex_root
  let r : Fin (d - 1) → ℝ := fun i => u ⟨d - 2 - i.val, by omega⟩
  have hr_anti : StrictAnti r := by
    intro i j hij
    have h1 := (hu_mem ⟨d - 2 - j.val, by omega⟩).2
    have h2 := (hu_mem ⟨d - 2 - i.val, by omega⟩).1
    have hle : ((d - 2 - j.val + 2 : ℕ) : ℝ) ≤ ((d - 2 - i.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : d - 2 - j.val + 2 ≤ d - 2 - i.val + 1)
    exact lt_of_le_of_lt (le_trans h1.le hle) h2
  have hr_pos : ∀ i, 0 < r i := fun i =>
    lt_trans (by positivity : (0 : ℝ) < ((d - 2 - i.val + 1 : ℕ) : ℝ)) (hu_mem ⟨d - 2 - i.val, by omega⟩).1
  have hr_root : ∀ i, g₀.eval (r i) = 0 := fun i => hu_root ⟨d - 2 - i.val, by omega⟩
  let Qprod : Polynomial ℝ := ∏ i : Fin (d - 1), (X - C (r i))
  have hQ_monic : Qprod.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hQ_deg : Qprod.natDegree = d - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  have hQ_dvd : Qprod ∣ g₀ := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ => Polynomial.dvd_iff_isRoot.mpr (hr_root i)
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hr_anti.injective.ne hij)))
  obtain ⟨L, hL_eq⟩ := hQ_dvd
  have hL_ne : L ≠ 0 := by intro h0; rw [h0, mul_zero] at hL_eq; exact hg₀_monic.ne_zero hL_eq
  have hL_deg : L.natDegree = 1 := by
    have h1 := congrArg Polynomial.natDegree hL_eq
    rw [hg₀_deg, Polynomial.natDegree_mul hQ_monic.ne_zero hL_ne, hQ_deg] at h1
    omega
  have hL_monic : L.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hL_eq
    rw [hg₀_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hL_c1 : L.coeff 1 = 1 := by rw [← hL_deg]; exact hL_monic.leadingCoeff
  have hL_form : L = X + C (L.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp [hL_c1]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < k + 2)]
      simp [Polynomial.coeff_X]
  have hL_c0 : L.coeff 0 = ∑ i : Fin (d - 1), r i := by
    have hcoeff := congrArg (fun p => p.coeff (d - 1)) hL_eq
    have hg1 : g₀.coeff (d - 1) = 0 := ((polyZeroSum_iff (by omega)).mp hg₀_zs).2
    rw [hg1, hL_form, mul_add, Polynomial.coeff_add,
      show d - 1 = (d - 2) + 1 by omega, mul_comm Qprod X, Polynomial.coeff_X_mul,
      show d - 2 + 1 = d - 1 by omega, mul_comm Qprod (C (L.coeff 0)), Polynomial.coeff_C_mul] at hcoeff
    have hQtop : Qprod.coeff (d - 1) = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
    have hQsub : Qprod.coeff (d - 2) = -(∑ i : Fin (d - 1), r i) := by
      have h1 := rootPoly_coeff_eq_esymm r (by omega : 1 ≤ d - 1)
      change (rootPoly r).coeff (d - 1 - 1) = _
      rw [h1, esymm_one_eval]; ring
    rw [hQtop, hQsub] at hcoeff
    linarith
  refine ⟨g₀, ⟨hg₀_zs, hg₀_monic, hg₀_deg, r, hr_anti, hr_pos, ?_⟩, hpres⟩
  rw [hL_eq, hL_form, hL_c0, mul_comm]

private noncomputable def boundedSubseq (v : ℕ → ℝ) (M : ℝ)
    (hex : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ |v m| ≤ M) : ℕ → ℕ
  | 0 => (hex 0).choose
  | n + 1 => (hex (boundedSubseq v M hex n + 1)).choose

private lemma exists_subseq_tendsto_or_tendsto_atTop {k : ℕ} (u : ℕ → Fin k → ℝ) :
    ∃ (φ : ℕ → ℕ) (A : Finset (Fin k)) (α : Fin k → ℝ),
      StrictMono φ ∧
      (∀ i ∈ A, Tendsto (fun m => |u (φ m) i|) atTop atTop) ∧
      (∀ i, i ∉ A → Tendsto (fun m => u (φ m) i) atTop (𝓝 (α i))) := by
  induction k with
  | zero =>
    exact ⟨id, ∅, fun i => i.elim0, strictMono_id, fun i hi => by simp at hi, fun i => i.elim0⟩
  | succ k ih =>
    let u_init : ℕ → Fin k → ℝ := fun m i => u m i.castSucc
    obtain ⟨φ₁, A₁, α₁, hφ₁, hA₁, hB₁⟩ := ih u_init
    let v : ℕ → ℝ := fun m => u (φ₁ m) (Fin.last k)
    by_cases hbdd : ∃ M : ℝ, ∀ N : ℕ, ∃ m ≥ N, |v m| ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      have hex : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ |v m| ≤ M := fun n => hM n
      let step := boundedSubseq v M hex
      have hstep_mono : StrictMono step := strictMono_nat_of_lt_succ fun n => by
        have h1 := (hex (step n + 1)).choose_spec.1
        change step n < (hex (step n + 1)).choose
        omega
      have hstep_mem : ∀ n, v (step n) ∈ Set.Icc (-M) M := fun n => by
        apply abs_le.mp
        cases n with
        | zero => exact (hex 0).choose_spec.2
        | succ n => exact (hex (step n + 1)).choose_spec.2
      obtain ⟨c, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hstep_mem
      let φ := φ₁ ∘ step ∘ ψ
      have hφ_mono : StrictMono φ := hφ₁.comp (hstep_mono.comp hψ_mono)
      let A : Finset (Fin (k + 1)) := A₁.map Fin.castSuccEmb
      let α : Fin (k + 1) → ℝ := Fin.snoc α₁ c
      refine ⟨φ, A, α, hφ_mono, ?_, ?_⟩
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact (hA₁ j hj).comp (hstep_mono.comp hψ_mono).tendsto_atTop
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro _
          simpa [φ, v, α, Function.comp_def] using hψ_lim
        · intro j hi
          have hj : j ∉ A₁ := fun h => hi (Finset.mem_map.mpr ⟨j, h, rfl⟩)
          simpa [φ, α, u_init, Function.comp_def] using (hB₁ j hj).comp (hstep_mono.comp hψ_mono).tendsto_atTop
    · push Not at hbdd
      have hv_top : Tendsto (fun m => |v m|) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        obtain ⟨N, hN⟩ := hbdd M
        exact ⟨N, fun m hm => (hN m hm).le⟩
      let A : Finset (Fin (k + 1)) := insert (Fin.last k) (A₁.map Fin.castSuccEmb)
      let α : Fin (k + 1) → ℝ := Fin.snoc α₁ 0
      refine ⟨φ₁, A, α, hφ₁, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hmem
        · exact hv_top
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hmem
          exact hA₁ j hj
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro hi
          exact absurd (Finset.mem_insert_self _ _) hi
        · intro j hi
          have hj : j ∉ A₁ := fun h => hi (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, h, rfl⟩))
          simpa [α, u_init] using hB₁ j hj

private lemma cauchy_root_bound {d : ℕ} {p : Polynomial ℝ} (hmon : p.Monic) (hdeg : p.natDegree = d)
    {M : ℝ} (hM : 0 ≤ M) (hcoeff : ∀ k < d, |p.coeff k| ≤ M)
    {z : ℂ} (hz : Polynomial.aeval z p = 0) :
    ‖z‖ ≤ 1 + M := by
  by_cases hz1 : ‖z‖ ≤ 1
  · linarith
  have hzgt : 1 < ‖z‖ := not_le.mp hz1
  have hsum : z ^ d + ∑ k ∈ Finset.range d, (p.coeff k : ℂ) * z ^ k = 0 := by
    have h1 := hz
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℝ ℂ) (by omega : p.natDegree < d + 1),
      Finset.sum_range_succ, ← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff, map_one, one_mul, hdeg] at h1
    simpa [add_comm] using h1
  have hzd : z ^ d = -(∑ k ∈ Finset.range d, (p.coeff k : ℂ) * z ^ k) := eq_neg_of_add_eq_zero_left hsum
  have hnorm : ‖z‖ ^ d ≤ ∑ k ∈ Finset.range d, M * ‖z‖ ^ k := by
    calc ‖z‖ ^ d = ‖z ^ d‖ := (norm_pow z d).symm
      _ = ‖-(∑ k ∈ Finset.range d, (p.coeff k : ℂ) * z ^ k)‖ := by rw [hzd]
      _ = ‖∑ k ∈ Finset.range d, (p.coeff k : ℂ) * z ^ k‖ := norm_neg _
      _ ≤ ∑ k ∈ Finset.range d, ‖(p.coeff k : ℂ) * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range d, M * ‖z‖ ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
          exact mul_le_mul_of_nonneg_right (hcoeff k (Finset.mem_range.mp hk)) (pow_nonneg (norm_nonneg z) k)
  have hgeom : (‖z‖ - 1) * ∑ k ∈ Finset.range d, ‖z‖ ^ k = ‖z‖ ^ d - 1 := by
    simpa [mul_comm] using geom_sum_mul ‖z‖ d
  have hbound : (‖z‖ - 1) * ‖z‖ ^ d ≤ M * (‖z‖ ^ d - 1) := by
    calc (‖z‖ - 1) * ‖z‖ ^ d
        ≤ (‖z‖ - 1) * ∑ k ∈ Finset.range d, M * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_left hnorm (by linarith)
      _ = M * ((‖z‖ - 1) * ∑ k ∈ Finset.range d, ‖z‖ ^ k) := by rw [← Finset.mul_sum]; ring
      _ = M * (‖z‖ ^ d - 1) := by rw [hgeom]
  have hpos : 0 < ‖z‖ ^ d := pow_pos (by linarith) d
  have hmul : (‖z‖ - 1) * ‖z‖ ^ d ≤ M * ‖z‖ ^ d := by nlinarith
  have hle : ‖z‖ - 1 ≤ M := le_of_mul_le_mul_right hmul hpos
  linarith

private lemma deriv_preserves_real_nodup_pos {f : Polynomial ℝ}
    (hfR : IsRealRooted f) (hfnd : f.roots.Nodup) (hdeg : 1 ≤ f.natDegree)
    (hpos : ∀ r ∈ f.roots, 0 < r) :
    f.derivative ≠ 0 ∧ f.derivative.natDegree = f.natDegree - 1 ∧
    IsRealRooted f.derivative ∧ f.derivative.roots.Nodup ∧
    (∀ r ∈ f.derivative.roots, 0 < r) := by
  have hfne : f ≠ 0 := by intro h0; rw [h0] at hdeg; simp at hdeg
  have hd_deg : f.derivative.natDegree = f.natDegree - 1 := natDegree_derivative_real hdeg
  have hd_ne : f.derivative ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p => p.coeff (f.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, show f.natDegree - 1 + 1 = f.natDegree by omega,
      Polynomial.coeff_zero] at hcoeff
    have hlc : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfne
    have hmul : (f.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((f.natDegree - 1 : ℕ) : ℝ) + 1 = (f.natDegree : ℝ) := by
      have : ((f.natDegree - 1 + 1 : ℕ) : ℝ) = (f.natDegree : ℝ) := by rw [Nat.sub_add_cancel hdeg]
      simpa using this
    rw [hcast] at hcoeff
    exact mul_ne_zero hlc hmul hcoeff
  have hcard : f.roots.toFinset.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hfnd, isRealRooted_iff_card_roots.mp hfR]
  let emb := f.roots.toFinset.orderEmbOfFin hcard
  have hstrict : StrictMono emb := emb.strictMono
  have hroots : ∀ i : Fin f.natDegree, f.eval (emb i) = 0 := fun i =>
    (Polynomial.mem_roots hfne).mp (Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hcard i))
  obtain ⟨v, hv_mono, hv_roots, hv_between⟩ := rolle_distinct_roots f emb hstrict hroots
  let S : Finset ℝ := Finset.image v Finset.univ
  have hScard : S.card = f.natDegree - 1 := by
    rw [Finset.card_image_of_injective _ hv_mono.injective, Finset.card_fin]
  have hS_sub : S ⊆ f.derivative.roots.toFinset := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd_ne).mpr (hv_roots j))
  have h1 : f.natDegree - 1 ≤ f.derivative.roots.toFinset.card :=
    hScard ▸ Finset.card_le_card hS_sub
  have h2 : f.derivative.roots.toFinset.card ≤ f.derivative.roots.card := Multiset.toFinset_card_le _
  have h3 : f.derivative.roots.card ≤ f.derivative.natDegree := Polynomial.card_roots' _
  have hcard_eq : f.derivative.roots.card = f.derivative.natDegree := by omega
  have htoF_eq : f.derivative.roots.toFinset.card = f.derivative.roots.card := by omega
  have hS_eq : S = f.derivative.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  refine ⟨hd_ne, hd_deg, isRealRooted_iff_card_roots.mpr hcard_eq,
    Multiset.toFinset_card_eq_card_iff_nodup.mp htoF_eq, ?_⟩
  intro r hr
  have hrS : r ∈ S := hS_eq ▸ Multiset.mem_toFinset.mpr hr
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hrS
  have hlt := (hv_between j ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ rfl rfl).1
  have hemb_pos : 0 < emb ⟨j.val, by omega⟩ :=
    hpos _ (Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hcard ⟨j.val, by omega⟩))
  exact lt_trans hemb_pos hlt

private lemma deriv_iter_preserves_real_nodup_pos {f : Polynomial ℝ}
    (hfne : f ≠ 0) (hfR : IsRealRooted f) (hfnd : f.roots.Nodup)
    (hpos : ∀ r ∈ f.roots, 0 < r) :
    ∀ s ≤ f.natDegree,
      Polynomial.derivative^[s] f ≠ 0 ∧
      (Polynomial.derivative^[s] f).natDegree = f.natDegree - s ∧
      IsRealRooted (Polynomial.derivative^[s] f) ∧
      (Polynomial.derivative^[s] f).roots.Nodup ∧
      (∀ r ∈ (Polynomial.derivative^[s] f).roots, 0 < r) := by
  intro s
  induction s with
  | zero => intro _; exact ⟨hfne, by simp, hfR, hfnd, hpos⟩
  | succ s ih =>
    intro hs
    obtain ⟨hne1, hdeg1, hR1, hnd1, hpos1⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨hne2, hdeg2, hR2, hnd2, hpos2⟩ := deriv_preserves_real_nodup_pos hR1 hnd1 (by omega) hpos1
    exact ⟨hne2, by omega, hR2, hnd2, hpos2⟩

private lemma coeffRev_real_nodup_pos {m : ℕ} {f : Polynomial ℝ}
    (hf_ne : f ≠ 0) (hdeg : f.natDegree = m) (hR : IsRealRooted f) (hnd : f.roots.Nodup)
    (hpos : ∀ r ∈ f.roots, 0 < r) :
    (coeffRev m f).natDegree = m ∧ IsRealRooted (coeffRev m f) ∧
    (coeffRev m f).roots.Nodup ∧ (∀ u ∈ (coeffRev m f).roots, 0 < u) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hf0 : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hrev : coeffRev 0 f = f := by unfold coeffRev; simp [← hf0]
    rw [hrev]; exact ⟨hdeg, hR, hnd, hpos⟩
  have hf_c0_ne : f.eval 0 ≠ 0 := fun h0 =>
    lt_irrefl 0 (hpos 0 ((Polynomial.mem_roots hf_ne).mpr h0))
  have hrev_top : (coeffRev m f).coeff m ≠ 0 := by
    rw [coeffRev_coeff, ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    exact hf_c0_ne
  have hrev_deg : (coeffRev m f).natDegree = m :=
    le_antisymm (coeffRev_natDegree_le m f) (Polynomial.le_natDegree_of_ne_zero hrev_top)
  have hrev_ne : coeffRev m f ≠ 0 := by intro h0; rw [h0] at hrev_top; simp at hrev_top
  have hrev_R : IsRealRooted (coeffRev m f) := (isRealRooted_coeffRev hdeg.le).mpr hR
  have hcard_f : f.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnd, isRealRooted_iff_card_roots.mp hR, hdeg]
  let S : Finset ℝ := f.roots.toFinset.image Inv.inv
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ inv_injective, hcard_f]
  have hS_sub : S ⊆ (coeffRev m f).roots.toFinset := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    have hr_pos : 0 < r := hpos r (Multiset.mem_toFinset.mp hr)
    have hr_ev : f.eval r = 0 := (Polynomial.mem_roots hf_ne).mp (Multiset.mem_toFinset.mp hr)
    have hrev_ev : (coeffRev m f).eval r⁻¹ = 0 := by
      rw [coeffRev_eval hdeg.le (inv_ne_zero hr_pos.ne'), one_div, inv_inv, hr_ev, mul_zero]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hrev_ne).mpr hrev_ev)
  have h1 : m ≤ (coeffRev m f).roots.toFinset.card :=
    calc m = S.card := hScard.symm
      _ ≤ (coeffRev m f).roots.toFinset.card := Finset.card_le_card hS_sub
  have h2 : (coeffRev m f).roots.toFinset.card ≤ (coeffRev m f).roots.card := Multiset.toFinset_card_le _
  have h3 : (coeffRev m f).roots.card ≤ m :=
    calc (coeffRev m f).roots.card ≤ (coeffRev m f).natDegree := Polynomial.card_roots' _
      _ = m := hrev_deg
  have htoF_eq : (coeffRev m f).roots.toFinset.card = (coeffRev m f).roots.card := by omega
  have hS_eq : S = (coeffRev m f).roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
  refine ⟨hrev_deg, hrev_R, Multiset.toFinset_card_eq_card_iff_nodup.mp htoF_eq, ?_⟩
  intro u hu
  have huS : u ∈ S := hS_eq ▸ Multiset.mem_toFinset.mpr hu
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp huS
  exact inv_pos.mpr (hpos r (Multiset.mem_toFinset.mp hr))

private lemma hookPolyPg_hyperbolic_iff_preserver {d : ℕ} (hd : 2 ≤ d)
    {g : Polynomial ℝ} (_hg : g ∈ polyZeroSum d) (hg_top : g.coeff d = 1) :
    IsHyperbolic (hookPolyPg d d g) (fun _ => 1) ↔
      ∀ x : Fin d → ℝ, ∑ i, x i = 0 → IsRealRooted (TgOp d d g (rootPoly x)) := by
  have heval1 : MvPolynomial.eval (fun _ => 1) (hookPolyPg d d g) = 1 := by
    rw [hookPolyPg_eval_one (by omega) le_rfl g, hg_top]
  constructor
  · rintro ⟨_, hall⟩ x hx_sum
    have hslice := hookPolyPg_slice_eq_TgOp (by omega) le_rfl g x hx_sum
    have hneg_slice : slicePoly (hookPolyPg d d g) x (fun _ => -1) =
        (slicePoly (hookPolyPg d d g) x (fun _ => 1)).comp (-X) := by
      refine Polynomial.funext fun t => ?_
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, slicePoly_eval, slicePoly_eval]
      exact congrArg (fun v => MvPolynomial.eval v (hookPolyPg d d g)) (funext fun i => by ring)
    rw [← hslice, hneg_slice]
    refine isRealRooted_mul (isRealRooted_C _) ?_
    have : (-X : Polynomial ℝ) = C (-1) * X + C 0 := by simp
    rw [this]
    exact (isRealRooted_comp_linear (by norm_num : (-1 : ℝ) ≠ 0)).mpr (hall x)
  · intro hall
    refine ⟨by rw [heval1]; exact one_ne_zero, fun y => ?_⟩
    set s : ℝ := (∑ i : Fin d, y i) / (d : ℝ)
    let x : Fin d → ℝ := fun i => y i - s
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx_sum : ∑ i : Fin d, x i = 0 := by
      simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, s]
      field_simp [hd0]; ring
    have hslice := hookPolyPg_slice_eq_TgOp (by omega) le_rfl g x hx_sum
    have hrel : slicePoly (hookPolyPg d d g) y (fun _ => 1) =
        C ((-1 : ℝ) ^ d) * (TgOp d d g (rootPoly x)).comp (C (-1) * X + C (-s)) := by
      refine Polynomial.funext fun t => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C,
        ← hslice, Polynomial.eval_mul, Polynomial.eval_C, slicePoly_eval, slicePoly_eval]
      have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
      rw [← mul_assoc, hsq, one_mul]
      have harg : (fun j => y j + (1 : ℝ) * t) = (fun j => x j + (-1 : ℝ) * (-1 * t + -s)) := by
        ext j; dsimp only [x]; ring
      simpa only [one_mul] using congrArg (fun v => MvPolynomial.eval v (hookPolyPg d d g)) harg
    rw [hrel]
    exact isRealRooted_mul (isRealRooted_C _)
      ((isRealRooted_comp_linear (by norm_num : (-1 : ℝ) ≠ 0)).mpr (hall x hx_sum))

/-- Step 2 of the homotopy proof: if `g* ∈ int(H_{+,0,d})` has `hookPolyPg d d g*` hyperbolic,
then `P* = T_{g*}(h_{x*})` has no multiple nonzero real root (`x* ∈ H_0 \ {0}`). -/
private lemma nonzero_root_simple_of_hyperbolic {d : ℕ} (hd : 3 ≤ d)
    {gStar : Polynomial ℝ} (hgStar : InIntHPlus d gStar)
    (hhyp : IsHyperbolic (hookPolyPg d d gStar) (fun _ => 1))
    {xStar : Fin d → ℝ} (hxStar_sum : ∑ i, xStar i = 0) (hxStar_ne : xStar ≠ 0)
    {ξ : ℝ} (hξ : ξ ≠ 0)
    (hP0 : (TgOp d d gStar (rootPoly xStar)).eval ξ = 0)
    (hP1 : (TgOp d d gStar (rootPoly xStar)).derivative.eval ξ = 0) :
    False := by
  set PStar : Polynomial ℝ := TgOp d d gStar (rootPoly xStar)
  have hPStar_top : PStar.coeff d = 1 := by
    dsimp only [PStar]
    rw [TgOp_coeff, ite_eq_left le_rfl, Nat.sub_self, ite_eq_right (by omega)]
    unfold normCoeff
    have hg_top : gStar.coeff d = 1 := by rw [← hgStar.2.2.1]; exact hgStar.2.1.leadingCoeff
    have hx_top : (rootPoly xStar).coeff d = 1 := by
      have hlc := (rootPoly_monic xStar).leadingCoeff
      rwa [Polynomial.leadingCoeff, rootPoly_natDegree xStar] at hlc
    simp [hg_top, hx_top]
  have hPStar_ne : PStar ≠ 0 := by intro h0; rw [h0] at hPStar_top; simp at hPStar_top
  obtain ⟨a, b, lam, ha2, hb2, hab, hlam_pos, hrp_eq⟩ :=
    (proof_prop_3_3_rp1_rolle hd).2 gStar hgStar hhyp xStar hxStar_sum hxStar_ne ξ hξ hP0 hP1
  obtain ⟨_, _, _, rStar, hrStar_anti, hrStar_pos, hgStar_eq⟩ := hgStar
  have htwob := proof_thm_1_2_twoblock (by omega) (by omega : 1 ≤ a) (by omega : 1 ≤ b) hab
    rStar hrStar_anti hrStar_pos
  let h2b : Polynomial ℝ := (X + C (b : ℝ)) ^ a * (X - C (a : ℝ)) ^ b
  have hrp_scale : rootPoly xStar = C (lam ^ d) * h2b.comp (C lam⁻¹ * X) := by
    rw [hrp_eq]
    dsimp only [h2b]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    have h1 : X + C (lam * (b : ℝ)) = C lam * (C lam⁻¹ * X + C (b : ℝ)) := by
      rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam_pos.ne', map_one, one_mul, ← map_mul]
    have h2 : X - C (lam * (a : ℝ)) = C lam * (C lam⁻¹ * X - C (a : ℝ)) := by
      rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam_pos.ne', map_one, one_mul, ← map_mul]
    rw [h1, h2, mul_pow, mul_pow, ← hab, pow_add, map_mul, ← map_pow, ← map_pow]
    ring
  have hPStar_sc : PStar = C (lam ^ d) * (TgOp d d gStar h2b).comp (C lam⁻¹ * X) := by
    ext k
    rw [Polynomial.coeff_C_mul, coeff_comp_C_mul_X, TgOp_coeff, TgOp_coeff]
    split_ifs with hkd h1
    · ring
    · have hnorm_sc : normCoeff d (rootPoly xStar) (d - k) = lam ^ (d - k) * normCoeff d h2b (d - k) := by
        unfold normCoeff
        rw [hrp_scale, Polynomial.coeff_C_mul, coeff_comp_C_mul_X]
        have hpow : lam ^ d * lam⁻¹ ^ (d - (d - k)) = lam ^ (d - k) := by
          rw [Nat.sub_sub_self hkd, inv_pow,
            show lam ^ d = lam ^ (d - k) * lam ^ k by rw [← pow_add, Nat.sub_add_cancel hkd]]
          field_simp [pow_ne_zero k hlam_pos.ne']
        calc lam ^ d * (h2b.coeff (d - (d - k)) * lam⁻¹ ^ (d - (d - k))) / (Nat.choose d (d - k) : ℝ)
            = (lam ^ d * lam⁻¹ ^ (d - (d - k))) * (h2b.coeff (d - (d - k)) / (Nat.choose d (d - k) : ℝ)) := by ring
          _ = lam ^ (d - k) * (h2b.coeff (d - (d - k)) / (Nat.choose d (d - k) : ℝ)) := by rw [hpow]
      change (Nat.choose d (d - k) : ℝ) * normCoeff d gStar (d - k) * normCoeff d (rootPoly xStar) (d - k) /
          (1 - ((d - k : ℕ) : ℝ)) = _
      rw [hnorm_sc]
      have hpow : lam ^ d * lam⁻¹ ^ k = lam ^ (d - k) := by
        rw [inv_pow, show lam ^ d = lam ^ (d - k) * lam ^ k by rw [← pow_add, Nat.sub_add_cancel hkd]]
        field_simp [pow_ne_zero k hlam_pos.ne']
      calc (Nat.choose d (d - k) : ℝ) * normCoeff d gStar (d - k) * (lam ^ (d - k) * normCoeff d h2b (d - k)) /
            (1 - ((d - k : ℕ) : ℝ))
          = lam ^ (d - k) * ((Nat.choose d (d - k) : ℝ) * normCoeff d gStar (d - k) * normCoeff d h2b (d - k) /
            (1 - ((d - k : ℕ) : ℝ))) := by ring
        _ = lam ^ d * (((Nat.choose d (d - k) : ℝ) * normCoeff d gStar (d - k) * normCoeff d h2b (d - k) /
            (1 - ((d - k : ℕ) : ℝ))) * lam⁻¹ ^ k) := by rw [← hpow]; ring
    · ring
  have hP2b_nd : (TgOp d d gStar h2b).roots.Nodup := by
    have := htwob.2.2.1; rw [← hgStar_eq] at this; exact this
  have hPStar_nd : PStar.roots.Nodup := by
    rw [hPStar_sc, roots_C_mul (pow_ne_zero d hlam_pos.ne'),
      roots_comp_C_mul_X (inv_ne_zero hlam_pos.ne')]
    exact Multiset.Nodup.map (fun u v huv => by
      have := congrArg (· * lam⁻¹) huv
      rwa [div_mul_cancel₀ _ (inv_ne_zero hlam_pos.ne'),
        div_mul_cancel₀ _ (inv_ne_zero hlam_pos.ne')] at this) hP2b_nd
  have hmult2 : 2 ≤ PStar.rootMultiplicity ξ := by
    rw [Polynomial.le_rootMultiplicity_iff hPStar_ne]
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hP0
    have hder := congrArg (fun p => p.derivative.eval ξ) hQ
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero] at hder
    rw [hP1] at hder
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hder.symm
    exact ⟨R, by rw [hQ, hR]; ring⟩
  have hle1 : PStar.rootMultiplicity ξ ≤ 1 := by
    rw [← Polynomial.count_roots]
    exact Multiset.nodup_iff_count_le_one.mp hPStar_nd ξ
  omega

/-- Step 3 of the homotopy proof: blow-up at `ξ* = 0` contradicts Lemma 2.3 + Lemma 2.4. -/
private lemma homotopy_step3_blowup_at_zero {d : ℕ} (hd : 3 ≤ d)
    {gSeq : ℕ → Polynomial ℝ} {gStar : Polynomial ℝ}
    (hgStar : InIntHPlus d gStar)
    (hgSeq_lim : ∀ k ≤ d, Tendsto (fun m => (gSeq m).coeff k) atTop (𝓝 (gStar.coeff k)))
    {xm : ℕ → Fin d → ℝ} {xStar : Fin d → ℝ}
    (hxStar_norm : ‖xStar‖ = 1) (hxStar_sum : ∑ i, xStar i = 0)
    (hxm_lim : Tendsto xm atTop (𝓝 xStar))
    {tm : ℕ → ℂ} (htm_im : ∀ m, (tm m).im ≠ 0)
    (htm_root : ∀ m, Polynomial.aeval (tm m) (TgOp d d (gSeq m) (rootPoly (xm m))) = 0)
    (htm_zero : Tendsto tm atTop (𝓝 0)) :
    False := by
  let rm : ℕ → ℝ := fun m => ‖tm m‖
  have hrm_pos : ∀ m, 0 < rm m := fun m => norm_pos_iff.mpr (fun h0 => by
    have := htm_im m; rw [h0] at this; simp at this)
  have hrm_lim : Tendsto rm atTop (𝓝 0) := by
    simpa [rm, Function.comp_def] using (continuous_norm.continuousAt.tendsto).comp htm_zero
  let wm : ℕ → ℂ := fun m => tm m / (rm m : ℂ)
  have hwm_norm : ∀ m, ‖wm m‖ = 1 := fun m => by
    simp only [wm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrm_pos m)]
    exact div_self (hrm_pos m).ne'
  have hwm_im : ∀ m, (wm m).im ≠ 0 := fun m => by
    simp only [wm, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
    exact mul_ne_zero (htm_im m) (inv_ne_zero (hrm_pos m).ne')
  have hS1_compact : IsCompact {z : ℂ | ‖z‖ = 1} :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_norm continuous_const)
      (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hz.le⟩)
  obtain ⟨wStar, hwStar_mem, ρ₁, hρ₁_mono, hρ₁_lim⟩ :=
    hS1_compact.tendsto_subseq hwm_norm
  have hwStar_norm : ‖wStar‖ = 1 := hwStar_mem
  obtain ⟨ρ₂, A, α, hρ₂_mono, hA_top, hB_lim⟩ :=
    exists_subseq_tendsto_or_tendsto_atTop (fun m i => xm (ρ₁ m) i / rm (ρ₁ m))
  let ρ : ℕ → ℕ := ρ₁ ∘ ρ₂
  have hρ_mono : StrictMono ρ := hρ₁_mono.comp hρ₂_mono
  have hw_lim : Tendsto (fun m => wm (ρ m)) atTop (𝓝 wStar) := hρ₁_lim.comp hρ₂_mono.tendsto_atTop
  have hxmρ_lim : Tendsto (fun m => xm (ρ m)) atTop (𝓝 xStar) := hxm_lim.comp hρ_mono.tendsto_atTop
  have hrmρ_lim : Tendsto (fun m => rm (ρ m)) atTop (𝓝 0) := hrm_lim.comp hρ_mono.tendsto_atTop
  have hxStar_nz_in_A : ∀ i : Fin d, xStar i ≠ 0 → i ∈ A := by
    intro i hxi
    by_contra hiA
    have hmul := (hB_lim i hiA).mul hrmρ_lim
    have hmul' : Tendsto (fun m => xm (ρ m) i) atTop (𝓝 (α i * 0)) :=
      hmul.congr fun m => div_mul_cancel₀ _ (hrm_pos (ρ m)).ne'
    rw [mul_zero] at hmul'
    have hlim2 : Tendsto (fun m => xm (ρ m) i) atTop (𝓝 (xStar i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hxmρ_lim
    exact hxi (tendsto_nhds_unique hlim2 hmul')
  have ha_ge2 : 2 ≤ A.card := by
    by_contra hlt
    have hle1 : A.card ≤ 1 := by omega
    have hnz_sub : (Finset.univ.filter (fun i : Fin d => xStar i ≠ 0)) ⊆ A := fun i hi =>
      hxStar_nz_in_A i (Finset.mem_filter.mp hi).2
    have hnz_le1 : (Finset.univ.filter (fun i : Fin d => xStar i ≠ 0)).card ≤ 1 :=
      le_trans (Finset.card_le_card hnz_sub) hle1
    have hall0 : ∀ i : Fin d, xStar i = 0 := by
      by_cases hcard0 : (Finset.univ.filter (fun i : Fin d => xStar i ≠ 0)).card = 0
      · intro i
        by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun i : Fin d => xStar i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have := Finset.card_pos.mpr ⟨i, hmem⟩; omega
      · have hcard1 : (Finset.univ.filter (fun i : Fin d => xStar i ≠ 0)).card = 1 := by omega
        obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1
        have hsum0 : ∑ i : Fin d, xStar i = xStar i₀ := by
          rw [Finset.sum_eq_single i₀]
          · intro i _ hne
            by_contra hne0
            have : i ∈ ({i₀} : Finset (Fin d)) := hi₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩
            exact hne (Finset.mem_singleton.mp this)
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have hi₀0 : xStar i₀ = 0 := by rw [← hsum0]; exact hxStar_sum
        have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin d => xStar i ≠ 0) :=
          hi₀_eq.symm ▸ Finset.mem_singleton_self i₀
        exact absurd hi₀0 (Finset.mem_filter.mp hi₀_mem).2
    have hx0 : xStar = 0 := funext hall0
    rw [hx0, norm_zero] at hxStar_norm; norm_num at hxStar_norm
  set a : ℕ := A.card
  set B : Finset (Fin d) := Finset.univ \ A
  set M : ℕ := d - a
  have hB_card : B.card = M := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hA_disj_B : Disjoint A B := Finset.disjoint_sdiff
  have ha_le_d : a ≤ d := by simpa [a] using Finset.card_le_univ A
  have hA_ev_ne : ∀ᶠ m in atTop, ∀ i ∈ A, xm (ρ m) i ≠ 0 := by
    have h1 : ∀ i ∈ A, ∀ᶠ m in atTop, xm (ρ m) i ≠ 0 := fun i hi => by
      have hgt : ∀ᶠ m in atTop, (1 : ℝ) < |xm (ρ m) i / rm (ρ m)| :=
        (hA_top i hi).eventually (Filter.eventually_gt_atTop (1 : ℝ))
      filter_upwards [hgt] with m hm h0
      rw [h0, zero_div, abs_zero] at hm; linarith
    exact (Filter.eventually_all_finset A).mpr h1
  let scaleM : ℕ → ℝ := fun m => (-1 : ℝ) ^ a * (∏ i ∈ A, xm (ρ m) i) * (rm (ρ m)) ^ M
  let Qm : ℕ → Polynomial ℝ := fun m =>
    C (scaleM m)⁻¹ * (TgOp d d (gSeq (ρ m)) (rootPoly (xm (ρ m)))).comp (C (rm (ρ m)) * X)
  let qInf : Polynomial ℝ := ∏ i ∈ B, (X - C (α i))
  let L : Polynomial ℝ :=
    ∑ j ∈ Finset.range (M + 1),
      C (normCoeff d gStar (a + j) / (1 - ((a + j : ℕ) : ℝ)) * qInf.coeff (M - j)) * X ^ (M - j)
  have hQm_deg : ∀ m, (Qm m).natDegree ≤ d := fun m => by
    calc (Qm m).natDegree
        ≤ ((TgOp d d (gSeq (ρ m)) (rootPoly (xm (ρ m)))).comp (C (rm (ρ m)) * X)).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
      _ ≤ (TgOp d d (gSeq (ρ m)) (rootPoly (xm (ρ m)))).natDegree * (C (rm (ρ m)) * X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul (TgOp_natDegree_le d d _ _)
          (le_trans Polynomial.natDegree_mul_le (by simp))
      _ = d := mul_one d
  have hL_deg_le : L.natDegree ≤ M := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    unfold L
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  have hL_coeff : ∀ j ≤ M,
      L.coeff (M - j) = normCoeff d gStar (a + j) / (1 - ((a + j : ℕ) : ℝ)) * qInf.coeff (M - j) := by
    intro j hjM
    unfold L
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j' hj' hne
      have hj'M : j' ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hqInf_coeff : ∀ j ≤ M,
      qInf.coeff (M - j) = (-1 : ℝ) ^ j * ∑ J ∈ B.powersetCard j, ∏ i ∈ J, α i := by
    intro j hjM
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card B = M by simpa using hB_card)
    let β : Fin M → ℝ := fun u => α (e.symm u).1
    have hq_eq : qInf = rootPoly β := by
      unfold qInf rootPoly
      refine Finset.prod_bij (fun i hi => e ⟨i, hi⟩) (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => congrArg Subtype.val (e.injective h))
        (fun u _ => ⟨(e.symm u).1, (e.symm u).2, by simp⟩)
        (fun i hi => by simp [β])
    rw [hq_eq, rootPoly_coeff_eq_esymm β hjM, esymm_eval_eq_sum_prod]
    congr 1
    refine Finset.sum_bij
      (fun s _ => s.image (fun u => (e.symm u).1))
      (fun s hs => Finset.mem_powersetCard.mpr ⟨fun i hi => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi; exact (e.symm u).2,
        by
          rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => e.symm.injective (Subtype.ext h))]
          exact (Finset.mem_powersetCard.mp hs).2⟩)
      (fun s₁ _ s₂ _ h => by
        ext u
        have hu : (e.symm u).1 ∈ s₁.image (fun v => (e.symm v).1) ↔
            (e.symm u).1 ∈ s₂.image (fun v => (e.symm v).1) := by rw [h]
        simp only [Finset.mem_image] at hu
        constructor
        · intro h1; obtain ⟨v, hv2, heq⟩ := hu.mp ⟨u, h1, rfl⟩
          exact (e.symm.injective (Subtype.ext heq)) ▸ hv2
        · intro h2; obtain ⟨v, hv1, heq⟩ := hu.mpr ⟨u, h2, rfl⟩
          exact (e.symm.injective (Subtype.ext heq)) ▸ hv1)
      (fun J hJ => by
        have hJB : J ⊆ B := (Finset.mem_powersetCard.mp hJ).1
        let fJ : {a // a ∈ J} → Fin M := fun x => e ⟨x.1, hJB x.2⟩
        have hfJ_inj : Function.Injective fJ :=
          fun x₁ x₂ h => Subtype.ext (by simpa using congrArg (fun z : B => z.1) (e.injective h))
        let s : Finset (Fin M) := J.attach.image fJ
        refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · dsimp only [s]
          rw [Finset.card_image_of_injective _ hfJ_inj, Finset.card_attach,
            (Finset.mem_powersetCard.mp hJ).2]
        · ext i; simp only [s, fJ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
          · intro hi; exact ⟨e ⟨i, hJB hi⟩, ⟨i, hi, rfl⟩, by simp⟩)
      (fun s _ =>
        (Finset.prod_image (fun u₁ _ u₂ _ h => e.symm.injective (Subtype.ext h))).symm)
  have hQm_lim : ∀ k ≤ d, Tendsto (fun m => (Qm m).coeff k) atTop (𝓝 (L.coeff k)) := by
    intro k hkd
    set t : ℕ := d - k
    have hterm_lim : ∀ I ∈ (Finset.univ : Finset (Fin d)).powersetCard t,
        Tendsto (fun m =>
          ((-1 : ℝ) ^ t * (∏ i ∈ I, xm (ρ m) i) * (rm (ρ m)) ^ k) / scaleM m) atTop
          (𝓝 (if hAI : A ⊆ I then (-1 : ℝ) ^ (t - a) * ∏ i ∈ I \ A, α i else 0)) := by
      intro I hI
      have hIcard : I.card = t := (Finset.mem_powersetCard.mp hI).2
      by_cases hAI : A ⊆ I
      · rw [dite_eq_left hAI]
        have hsub_card : (I \ A).card = t - a := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAI, hIcard]
        have hsub_B : I \ A ⊆ B := fun i hi => by
          rw [Finset.mem_sdiff] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
        have hprod_lim : Tendsto (fun m => (-1 : ℝ) ^ (t - a) * ∏ i ∈ I \ A, (xm (ρ m) i / rm (ρ m)))
            atTop (𝓝 ((-1 : ℝ) ^ (t - a) * ∏ i ∈ I \ A, α i)) :=
          tendsto_const_nhds.mul (tendsto_finsetProd (I \ A) fun i hi =>
            hB_lim i (Finset.mem_sdiff.mp (hsub_B hi)).2)
        refine hprod_lim.congr' ?_
        filter_upwards [hA_ev_ne] with m hmA
        have hprodA_ne : (∏ i ∈ A, xm (ρ m) i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hmA
        have hrm_ne : rm (ρ m) ≠ 0 := (hrm_pos (ρ m)).ne'
        have hI_split : ∏ i ∈ I, xm (ρ m) i = (∏ i ∈ A, xm (ρ m) i) * ∏ i ∈ I \ A, xm (ρ m) i := by
          rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hAI]
        have hdiv_prod : ∏ i ∈ I \ A, (xm (ρ m) i / rm (ρ m)) =
            (∏ i ∈ I \ A, xm (ρ m) i) / (rm (ρ m)) ^ (t - a) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, hsub_card]
        have ha_le_t : a ≤ t := by have := Finset.card_le_card hAI; omega
        have hsign : (-1 : ℝ) ^ t / (-1 : ℝ) ^ a = (-1 : ℝ) ^ (t - a) := by
          rw [show (-1 : ℝ) ^ t = (-1 : ℝ) ^ a * (-1 : ℝ) ^ (t - a) by
            rw [← pow_add, Nat.add_sub_cancel' ha_le_t]]
          have : (-1 : ℝ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
          field_simp [this]
        have hpow_r : (rm (ρ m)) ^ k / (rm (ρ m)) ^ M = ((rm (ρ m)) ^ (t - a))⁻¹ := by
          have heq : M = k + (t - a) := by omega
          rw [heq, pow_add]
          field_simp [pow_ne_zero k hrm_ne, pow_ne_zero (t - a) hrm_ne]
        simp only [scaleM, hI_split, hdiv_prod]
        calc (-1 : ℝ) ^ (t - a) * ((∏ i ∈ I \ A, xm (ρ m) i) / rm (ρ m) ^ (t - a))
            = ((-1 : ℝ) ^ t / (-1 : ℝ) ^ a) * (∏ i ∈ I \ A, xm (ρ m) i) * ((rm (ρ m)) ^ (t - a))⁻¹ := by
                rw [hsign]; ring
          _ = ((-1 : ℝ) ^ t / (-1 : ℝ) ^ a) * (∏ i ∈ I \ A, xm (ρ m) i) *
                ((rm (ρ m)) ^ k / (rm (ρ m)) ^ M) := by rw [hpow_r]
          _ = (-1 : ℝ) ^ t * ((∏ i ∈ A, xm (ρ m) i) * ∏ i ∈ I \ A, xm (ρ m) i) * rm (ρ m) ^ k /
                ((-1 : ℝ) ^ a * (∏ i ∈ A, xm (ρ m) i) * rm (ρ m) ^ M) := by
                have h1 : (-1 : ℝ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
                field_simp [h1, hprodA_ne, pow_ne_zero M hrm_ne]
      · rw [dite_eq_right hAI]
        have hAne : (A \ I).Nonempty := Finset.sdiff_nonempty.mpr hAI
        have hIB_sub : I \ A ⊆ B := fun i hi => by
          rw [Finset.mem_sdiff] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
        have hnum_lim : Tendsto (fun m => ∏ i ∈ I \ A, |xm (ρ m) i / rm (ρ m)|) atTop
            (𝓝 (∏ i ∈ I \ A, |α i|)) :=
          tendsto_finsetProd (I \ A) fun i hi =>
            (hB_lim i (Finset.mem_sdiff.mp (hIB_sub hi)).2).abs
        have hden_top : Tendsto (fun m => ∏ i ∈ A \ I, |xm (ρ m) i / rm (ρ m)|) atTop atTop := by
          obtain ⟨i₀, hi₀⟩ := hAne
          have hge1 : ∀ᶠ m in atTop, ∀ i ∈ (A \ I).erase i₀, (1 : ℝ) ≤ |xm (ρ m) i / rm (ρ m)| := by
            refine (Filter.eventually_all_finset _).mpr fun i hi => ?_
            exact (hA_top i (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).1).eventually
              (Filter.eventually_ge_atTop (1 : ℝ))
          have hi₀_top : Tendsto (fun m => |xm (ρ m) i₀ / rm (ρ m)|) atTop atTop :=
            hA_top i₀ (Finset.mem_sdiff.mp hi₀).1
          refine tendsto_atTop_mono' atTop ?_ hi₀_top
          filter_upwards [hge1] with m hm
          rw [← Finset.mul_prod_erase _ _ hi₀]
          have hprod_ge1 : (1 : ℝ) ≤ ∏ i ∈ (A \ I).erase i₀, |xm (ρ m) i / rm (ρ m)| := by
            have haux : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ), (∀ i ∈ s, (1 : ℝ) ≤ f i) → 1 ≤ ∏ i ∈ s, f i := by
              intro s f; classical
              induction s using Finset.induction_on with
              | empty => intro _; simp
              | insert x s hx ih =>
                intro hf
                rw [Finset.prod_insert hx]
                have h1 := hf x (Finset.mem_insert_self x s)
                have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
                nlinarith
            exact haux _ _ hm
          have h0 : 0 ≤ |xm (ρ m) i₀ / rm (ρ m)| := abs_nonneg _
          nlinarith
        have hdiv_zero : Tendsto (fun m =>
            (∏ i ∈ I \ A, |xm (ρ m) i / rm (ρ m)|) / (∏ i ∈ A \ I, |xm (ρ m) i / rm (ρ m)|))
            atTop (𝓝 0) :=
          hnum_lim.div_atTop hden_top
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine hdiv_zero.congr' ?_
        filter_upwards [hA_ev_ne] with m hmA
        rw [Real.norm_eq_abs]
        have hrm_pos' : 0 < rm (ρ m) := hrm_pos (ρ m)
        have hrm_ne : rm (ρ m) ≠ 0 := hrm_pos'.ne'
        have hdisj1 : Disjoint (I ∩ A) (I \ A) :=
          Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hdisj2 : Disjoint (I ∩ A) (A \ I) :=
          Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
        have hI_union : I ∩ A ∪ I \ A = I := by
          ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hA_union : I ∩ A ∪ A \ I = A := by
          ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hI_split : ∏ i ∈ I, |xm (ρ m) i| =
            (∏ i ∈ I ∩ A, |xm (ρ m) i|) * ∏ i ∈ I \ A, |xm (ρ m) i| := by
          rw [← Finset.prod_union hdisj1, hI_union]
        have hA_split : ∏ i ∈ A, |xm (ρ m) i| =
            (∏ i ∈ I ∩ A, |xm (ρ m) i|) * ∏ i ∈ A \ I, |xm (ρ m) i| := by
          rw [← Finset.prod_union hdisj2, hA_union]
        have hIA_ne : (∏ i ∈ I ∩ A, |xm (ρ m) i|) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi => abs_ne_zero.mpr (hmA i (Finset.mem_inter.mp hi).2)
        have hAI_ne : (∏ i ∈ A \ I, |xm (ρ m) i|) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi => abs_ne_zero.mpr (hmA i (Finset.mem_sdiff.mp hi).1)
        have hcard_bal : (I \ A).card + k = (A \ I).card + M := by
          have h1 := Finset.card_sdiff_add_card_inter I A
          have h2 := Finset.card_sdiff_add_card_inter A I
          rw [Finset.inter_comm] at h2
          omega
        simp only [scaleM, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos hrm_pos', Finset.abs_prod, Finset.prod_div_distrib, Finset.prod_const]
        rw [hI_split, hA_split]
        have hr_bal : rm (ρ m) ^ (I \ A).card * rm (ρ m) ^ k =
            rm (ρ m) ^ (A \ I).card * rm (ρ m) ^ M := by
          rw [← pow_add, ← pow_add, hcard_bal]
        have hr1 : rm (ρ m) ^ (I \ A).card ≠ 0 := pow_ne_zero _ hrm_ne
        have hr2 : rm (ρ m) ^ (A \ I).card ≠ 0 := pow_ne_zero _ hrm_ne
        have hr3 : rm (ρ m) ^ M ≠ 0 := pow_ne_zero _ hrm_ne
        field_simp [hIA_ne, hAI_ne, hr1, hr2, hr3]
        linear_combination -(∏ i ∈ I \ A, |xm (ρ m) i|) * hr_bal
    by_cases ht1 : t = 1
    · have hk_gt : M < k := by omega
      have hLk0 : L.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_deg_le hk_gt)
      rw [hLk0]
      refine tendsto_const_nhds.congr fun m => ?_
      simp only [Qm, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, TgOp_coeff,
        ite_eq_left hkd, show d - k = t from rfl, ht1, ↓reduceIte, zero_mul, mul_zero]
    · have hg_lim_t : Tendsto (fun m => normCoeff d (gSeq (ρ m)) t / (1 - (t : ℝ))) atTop
          (𝓝 (normCoeff d gStar t / (1 - (t : ℝ)))) := by
        unfold normCoeff
        exact (((hgSeq_lim (d - t) (Nat.sub_le d t)).comp hρ_mono.tendsto_atTop).div_const _).div_const _
      have hsum_lim := tendsto_finsetSum ((Finset.univ : Finset (Fin d)).powersetCard t) hterm_lim
      have hprod_lim := hg_lim_t.mul hsum_lim
      have hrhs_eq : (normCoeff d gStar t / (1 - (t : ℝ))) *
          (∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard t,
            if hAI : A ⊆ I then (-1 : ℝ) ^ (t - a) * ∏ i ∈ I \ A, α i else 0) = L.coeff k := by
        by_cases hkM : k ≤ M
        · set j : ℕ := M - k
          have hkj : k = M - j := by omega
          have htj : t = a + j := by omega
          rw [hkj, hL_coeff j (by omega), hqInf_coeff j (by omega), htj]
          congr 1
          have hite : ∀ I : Finset (Fin d),
              (if hAI : A ⊆ I then (-1 : ℝ) ^ (a + j - a) * ∏ i ∈ I \ A, α i else 0) =
              if A ⊆ I then (-1 : ℝ) ^ j * ∏ i ∈ I \ A, α i else 0 := fun I => by
            split_ifs <;> simp
          rw [Finset.sum_congr rfl (fun I _ => hite I), ← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun I _ => I \ A)
            (fun I hI => by
              have h1 := Finset.mem_filter.mp hI
              have h2 := Finset.mem_powersetCard.mp h1.1
              exact Finset.mem_powersetCard.mpr ⟨fun i hi => by
                rw [Finset.mem_sdiff] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩,
                by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h1.2, h2.2]; omega⟩)
            (fun I₁ hI₁ I₂ hI₂ h => by
              have h1 := (Finset.mem_filter.mp hI₁).2
              have h2 := (Finset.mem_filter.mp hI₂).2
              rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h])
            (fun J hJ => by
              have hJB : J ⊆ B := (Finset.mem_powersetCard.mp hJ).1
              have hJcard : J.card = j := (Finset.mem_powersetCard.mp hJ).2
              have hdisj : Disjoint A J := Finset.disjoint_of_subset_right hJB hA_disj_B
              refine ⟨A ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                Finset.subset_union_left⟩, ?_⟩
              · rw [Finset.card_union_of_disjoint hdisj, hJcard]
              · exact Finset.union_sdiff_cancel_left hdisj)
            (fun _ _ => rfl)
        · have hLk0 : L.coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_deg_le (not_le.mp hkM))
          rw [hLk0]
          have hsum0 : ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard t,
              (if hAI : A ⊆ I then (-1 : ℝ) ^ (t - a) * ∏ i ∈ I \ A, α i else 0) = 0 := by
            refine Finset.sum_eq_zero fun I hI => ?_
            have hIcard : I.card = t := (Finset.mem_powersetCard.mp hI).2
            rw [dite_eq_right (fun hAI => by have := Finset.card_le_card hAI; omega)]
          rw [hsum0, mul_zero]
      rw [hrhs_eq] at hprod_lim
      refine hprod_lim.congr fun m => ?_
      simp only [Qm, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, TgOp_coeff,
        ite_eq_left hkd, show d - k = t from rfl, ite_eq_right ht1]
      have hch : (Nat.choose d t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hrp_coeff : (rootPoly (xm (ρ m))).coeff (d - t) =
          (-1 : ℝ) ^ t * ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard t, ∏ i ∈ I, xm (ρ m) i := by
        rw [rootPoly_coeff_eq_esymm _ (by omega), esymm_eval_eq_sum_prod]
      have hnc_cancel : (Nat.choose d t : ℝ) * normCoeff d (gSeq (ρ m)) t *
          normCoeff d (rootPoly (xm (ρ m))) t =
          normCoeff d (gSeq (ρ m)) t * (rootPoly (xm (ρ m))).coeff (d - t) := by
        unfold normCoeff; field_simp [hch]
      rw [hnc_cancel, hrp_coeff, Finset.mul_sum]
      conv_rhs =>
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => by ring
  have hQm_root : ∀ m, Polynomial.aeval (wm (ρ m)) (Qm m) = 0 := fun m => by
    simp only [Qm, map_mul, Polynomial.aeval_C]
    have harg : (algebraMap ℝ ℂ) (rm (ρ m)) * wm (ρ m) = tm (ρ m) := by
      change (rm (ρ m) : ℂ) * (tm (ρ m) / (rm (ρ m) : ℂ)) = tm (ρ m)
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hrm_pos (ρ m)).ne')
    have hcomp_ev : Polynomial.aeval (wm (ρ m))
        ((TgOp d d (gSeq (ρ m)) (rootPoly (xm (ρ m)))).comp (C (rm (ρ m)) * X)) =
        Polynomial.aeval (tm (ρ m)) (TgOp d d (gSeq (ρ m)) (rootPoly (xm (ρ m)))) := by
      rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, harg]
    rw [hcomp_ev, htm_root (ρ m), mul_zero]
  have hL_hurw := hurwitz_nonreal_limit (d := d) hQm_deg (le_trans hL_deg_le (by omega))
    hQm_lim (fun m => hwm_im (ρ m)) hQm_root hw_lim
  obtain ⟨_, _, _, rStar, hrStar_anti, hrStar_pos, hgStar_eq⟩ := hgStar
  have hDg_info := proof_lem_2_3_Dg_interlace hd rStar hrStar_anti hrStar_pos
  have haStar_ne : ∀ k, 2 ≤ k → k ≤ d → normCoeff d gStar k ≠ 0 := fun k hk2 hkd => by
    have hpos := hDg_info.2.2.2.2 k hk2 hkd
    rw [← hgStar_eq] at hpos
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hqInf_monic : qInf.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hqInf_deg : qInf.natDegree = M := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hB_card]
  have hqInf_top : qInf.coeff M = 1 := by
    have hlc := hqInf_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hqInf_deg] at hlc
  have hL_top : L.coeff M = normCoeff d gStar a / (1 - (a : ℝ)) := by
    have h := hL_coeff 0 (Nat.zero_le M)
    simp only [Nat.sub_zero, add_zero] at h
    rw [h, hqInf_top, mul_one]
  have hL_top_ne : L.coeff M ≠ 0 := by
    rw [hL_top]
    refine div_ne_zero (haStar_ne a ha_ge2 ha_le_d) ?_
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge2
    linarith
  have hL_deg : L.natDegree = M := le_antisymm hL_deg_le (Polynomial.le_natDegree_of_ne_zero hL_top_ne)
  have hL_ne : L ≠ 0 := by intro h0; rw [h0] at hL_top_ne; simp at hL_top_ne
  by_cases hM0 : M = 0
  · have hL_const : L = C (L.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (hM0 ▸ hL_deg)
    have hc0_ne : L.coeff 0 ≠ 0 := hM0 ▸ hL_top_ne
    rcases hL_hurw with ⟨_, hroot⟩ | ⟨_, hroot, _⟩
    · rw [hL_const, Polynomial.aeval_C] at hroot
      exact hc0_ne (Complex.ofReal_eq_zero.mp hroot)
    · rw [hL_const, Polynomial.eval_C] at hroot
      exact hc0_ne hroot
  by_cases hM1 : M = 1
  · have hL_R : IsRealRooted L := isRealRooted_of_natDegree_le_one (by omega)
    rcases hL_hurw with ⟨him, hroot⟩ | ⟨_, _, hder⟩
    · exact him ((isRealRooted_iff_complex_roots_real hL_ne).mp hL_R wStar hroot)
    · have hL_lin : L.derivative = C (L.coeff 1) := by
        have h1 : L = C (L.coeff 1) * X + C (L.coeff 0) := by
          ext k; rcases k with _ | _ | k
          · simp
          · simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < k + 2)]
            simp
        rw [h1]; simp
      rw [hL_lin, Polynomial.eval_C] at hder
      exact (hM1 ▸ hL_top_ne) hder
  have hM2 : 2 ≤ M := by omega
  let Dg : Polynomial ℝ := polarDeriv d gStar
  have hDg_deg : Dg.natDegree = d - 2 := by
    have := hDg_info.1; rw [← hgStar_eq] at this; exact this
  have hDg_ne : Dg ≠ 0 := by
    have hlt := hDg_info.2.2.1; rw [← hgStar_eq] at hlt
    change Dg.coeff (d - 2) < 0 at hlt
    intro h0; rw [h0] at hlt; simp at hlt
  obtain ⟨ν, hν_anti, hν_pos, hν_root, _⟩ := hDg_info.2.2.2.1
  have hDg_R_nd_pos : IsRealRooted Dg ∧ Dg.roots.Nodup ∧ (∀ r ∈ Dg.roots, 0 < r) := by
    let Sν : Finset ℝ := Finset.univ.image ν
    have hSν_card : Sν.card = d - 2 := by
      rw [Finset.card_image_of_injective _ hν_anti.injective, Finset.card_fin]
    have hSν_sub : Sν ⊆ Dg.roots.toFinset := by
      intro r hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      have hj := hν_root j; rw [← hgStar_eq] at hj
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hDg_ne).mpr hj)
    have h1 : d - 2 ≤ Dg.roots.toFinset.card := hSν_card ▸ Finset.card_le_card hSν_sub
    have h2 : Dg.roots.toFinset.card ≤ Dg.roots.card := Multiset.toFinset_card_le _
    have h3 : Dg.roots.card ≤ d - 2 := hDg_deg ▸ Polynomial.card_roots' _
    have hSν_eq : Sν = Dg.roots.toFinset := Finset.eq_of_subset_of_card_le hSν_sub (by omega)
    refine ⟨isRealRooted_iff_card_roots.mpr (by omega),
      Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega), fun r hr => ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hSν_eq ▸ Multiset.mem_toFinset.mpr hr)
    exact hν_pos j
  have hR_Dg := coeffRev_real_nodup_pos hDg_ne hDg_deg hDg_R_nd_pos.1 hDg_R_nd_pos.2.1 hDg_R_nd_pos.2.2
  have hR_Dg_ne : coeffRev (d - 2) Dg ≠ 0 := by
    intro h0; have := hR_Dg.1; rw [h0] at this; simp at this; omega
  have hDer := deriv_iter_preserves_real_nodup_pos hR_Dg_ne hR_Dg.2.1 hR_Dg.2.2.1 hR_Dg.2.2.2 (a - 2) (by omega)
  let Ga : Polynomial ℝ := coeffRev M (derivative^[a - 2] (coeffRev (d - 2) Dg))
  have hDer_deg : (derivative^[a - 2] (coeffRev (d - 2) Dg)).natDegree = M := by
    rw [hDer.2.1, hR_Dg.1]; omega
  have hGa_info := coeffRev_real_nodup_pos hDer.1 hDer_deg hDer.2.2.1 hDer.2.2.2.1 hDer.2.2.2.2
  have hL_eq_sz : L = C (-((Nat.factorial M : ℝ) / (Nat.factorial d : ℝ))) * szegoComp M Ga qInf := by
    have hcoeff_iter : ∀ (s : ℕ) (p : Polynomial ℝ) (j : ℕ),
        (derivative^[s] p).coeff j = (Nat.descFactorial (j + s) s : ℝ) * p.coeff (j + s) := by
      intro s
      induction s with
      | zero => intro p j; simp
      | succ s ih =>
        intro p j
        rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih,
          show j + 1 + s = j + (s + 1) by omega]
        have hdesc : Nat.descFactorial (j + (s + 1)) (s + 1) =
            (j + 1) * Nat.descFactorial (j + 1 + s) s := by
          rw [show j + (s + 1) = (j + 1) + s by omega, Nat.descFactorial_succ]
          have hsub : j + 1 + s - s = j + 1 := by omega
          rw [hsub, mul_comm]
        rw [show j + 1 + s = j + (s + 1) by omega] at hdesc
        push_cast [hdesc]; ring
    ext k
    rw [Polynomial.coeff_C_mul]
    by_cases hkM : k ≤ M
    · set j : ℕ := M - k
      have hkj : k = M - j := by omega
      rw [hkj, hL_coeff j (by omega)]
      unfold szegoComp
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        have hchM : (Nat.choose M j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hGa_c : Ga.coeff (M - j) =
            ((Nat.factorial d : ℝ) / (Nat.factorial M : ℝ)) * (Nat.choose M j : ℝ) *
              normCoeff d gStar (a + j) / (((a + j : ℕ) : ℝ) - 1) := by
          dsimp only [Ga]
          rw [coeffRev_coeff, ite_eq_left (Nat.sub_le M j), Nat.sub_sub_self (by omega : j ≤ M),
            hcoeff_iter (a - 2), coeffRev_coeff, ite_eq_left (by omega : j + (a - 2) ≤ d - 2)]
          have hsub_eq : d - 2 - (j + (a - 2)) = d - (a + j) := by omega
          rw [hsub_eq, polarDeriv_coeff]
          have hdm : (d : ℝ) - ((d - (a + j) : ℕ) : ℝ) = ((a + j : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : a + j ≤ d)]; push_cast; ring
          rw [hdm]
          unfold normCoeff
          have hch_d : (Nat.choose d (a + j) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
          have hden1 : ((a + j : ℕ) : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ ((a + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ a + j)
            linarith
          have hfM : (Nat.factorial M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
          have hnat_id :
              Nat.descFactorial (j + (a - 2)) (a - 2) * (a + j - 1) * (a + j) * Nat.choose d (a + j) *
                Nat.factorial M = Nat.factorial d * Nat.choose M j := by
            have h1 : Nat.factorial j * Nat.descFactorial (j + (a - 2)) (a - 2) =
                Nat.factorial (a + j - 2) := by
              have hfac := Nat.factorial_mul_descFactorial (n := a + j - 2) (k := a - 2) (by omega)
              rw [show a + j - 2 - (a - 2) = j by omega] at hfac
              rw [show j + (a - 2) = a + j - 2 by omega]
              exact hfac
            have h2 : Nat.factorial (a + j) = (a + j) * ((a + j - 1) * Nat.factorial (a + j - 2)) := by
              have h2a : a + j = (a + j - 1) + 1 := by omega
              have h2b : a + j - 1 = (a + j - 2) + 1 := by omega
              conv_lhs => rw [h2a, Nat.factorial_succ, h2b, Nat.factorial_succ]
              rw [← h2b, ← h2a]
            have h3 : Nat.choose d (a + j) * Nat.factorial (a + j) * Nat.factorial (M - j) =
                Nat.factorial d := by
              have := Nat.choose_mul_factorial_mul_factorial (by omega : a + j ≤ d)
              rwa [show d - (a + j) = M - j by omega] at this
            have h4 : Nat.choose M j * Nat.factorial j * Nat.factorial (M - j) =
                Nat.factorial M :=
              Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ M)
            have hnz : 0 < Nat.factorial j * Nat.factorial (M - j) :=
              Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
            apply Nat.eq_of_mul_eq_mul_right hnz
            calc Nat.descFactorial (j + (a - 2)) (a - 2) * (a + j - 1) * (a + j) *
                    Nat.choose d (a + j) * Nat.factorial M * (Nat.factorial j * Nat.factorial (M - j))
                = Nat.choose d (a + j) * ((a + j) * ((a + j - 1) *
                    (Nat.factorial j * Nat.descFactorial (j + (a - 2)) (a - 2)))) *
                    Nat.factorial (M - j) * Nat.factorial M := by ring
              _ = Nat.choose d (a + j) * ((a + j) * ((a + j - 1) * Nat.factorial (a + j - 2))) *
                    Nat.factorial (M - j) * Nat.factorial M := by rw [h1]
              _ = Nat.choose d (a + j) * Nat.factorial (a + j) * Nat.factorial (M - j) *
                    Nat.factorial M := by rw [← h2]
              _ = Nat.factorial d * Nat.factorial M := by rw [h3]
              _ = Nat.factorial d * (Nat.choose M j * Nat.factorial j * Nat.factorial (M - j)) := by rw [← h4]
              _ = Nat.factorial d * Nat.choose M j * (Nat.factorial j * Nat.factorial (M - j)) := by ring
          have hreal_id :
              (Nat.descFactorial (j + (a - 2)) (a - 2) : ℝ) * (((a + j : ℕ) : ℝ) - 1) *
                ((a + j : ℕ) : ℝ) * (Nat.choose d (a + j) : ℝ) * (Nat.factorial M : ℝ) =
              (Nat.factorial d : ℝ) * (Nat.choose M j : ℝ) := by
            have hsub_cast : ((a + j - 1 : ℕ) : ℝ) = ((a + j : ℕ) : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ a + j)]; simp
            rw [← hsub_cast]; exact_mod_cast hnat_id
          field_simp [hch_d, hden1, hfM]
          linear_combination gStar.coeff (d - (a + j)) * hreal_id
        have hnc_sz : (Nat.choose M j : ℝ) * normCoeff M Ga j * normCoeff M qInf j =
            ((Nat.factorial d : ℝ) / (Nat.factorial M : ℝ)) *
              normCoeff d gStar (a + j) / (((a + j : ℕ) : ℝ) - 1) * qInf.coeff (M - j) := by
          rw [show normCoeff M Ga j = Ga.coeff (M - j) / (Nat.choose M j : ℝ) from rfl,
            show normCoeff M qInf j = qInf.coeff (M - j) / (Nat.choose M j : ℝ) from rfl, hGa_c]
          field_simp [hchM]
        rw [hnc_sz]
        have hfd : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        have hfM : (Nat.factorial M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
        have haj_ge2 : (2 : ℝ) ≤ ((a + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ a + j)
        have hden1 : ((a + j : ℕ) : ℝ) - 1 ≠ 0 := by linarith
        have hden2 : 1 - ((a + j : ℕ) : ℝ) ≠ 0 := by linarith
        field_simp [hfd, hfM, hden1, hden2]
        ring
      · intro j' hj' hne
        have hj'M : j' ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · have hLk0 : L.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_deg_le (not_le.mp hkM))
      rw [hLk0]
      unfold szegoComp
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero, mul_zero]
      intro j hj
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  by_cases hmono : ∃ c : ℝ, qInf = C c * X ^ M
  · obtain ⟨c, hc⟩ := hmono
    have hc1 : c = 1 := by
      have hlc := congrArg (fun p => p.coeff M) hc
      rw [hqInf_top, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hlc
      exact hlc.symm
    subst hc1
    have hL_mono : L = C (normCoeff d gStar a / (1 - (a : ℝ))) * X ^ M := by
      ext k
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hkM : k = M
      · subst hkM; rw [ite_eq_left rfl, hL_top]
      · rw [ite_eq_right hkM]
        by_cases hle : k ≤ M
        · set j : ℕ := M - k
          have hj_pos : 1 ≤ j := by omega
          have hkj : k = M - j := by omega
          rw [hkj, hL_coeff j (by omega), hc, map_one, one_mul, Polynomial.coeff_X_pow,
            ite_eq_right (by omega), mul_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_deg_le (not_le.mp hle))
    have hw_ne0 : wStar ≠ 0 := by intro h0; rw [h0, norm_zero] at hwStar_norm; norm_num at hwStar_norm
    have hc_ne : normCoeff d gStar a / (1 - (a : ℝ)) ≠ 0 := hL_top ▸ hL_top_ne
    rcases hL_hurw with ⟨_, hroot⟩ | ⟨him, hroot, _⟩
    · rw [hL_mono, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        mul_eq_zero, pow_eq_zero_iff (by omega)] at hroot
      rcases hroot with h0 | h0
      · exact hc_ne (Complex.ofReal_eq_zero.mp h0)
      · exact hw_ne0 h0
    · rw [hL_mono, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_eq_zero, pow_eq_zero_iff (by omega)] at hroot
      rcases hroot with h0 | h0
      · exact hc_ne h0
      · exact hw_ne0 (Complex.ext h0 him)
  · have hqInf_R : IsRealRooted qInf :=
      isRealRooted_prod B _ (fun _ _ => isRealRooted_X_sub_C _)
    have hsz_R : IsRealRooted (szegoComp M Ga qInf) :=
      szego_composition hGa_info.1.le hqInf_deg.le hGa_info.2.1 hqInf_R
        (Or.inl fun r hr => (hGa_info.2.2.2 r hr).le)
    have hL_R : IsRealRooted L := by
      rw [hL_eq_sz]; exact isRealRooted_mul (isRealRooted_C _) hsz_R
    rcases hL_hurw with ⟨him, hroot⟩ | ⟨him, hroot, hder⟩
    · exact him ((isRealRooted_iff_complex_roots_real hL_ne).mp hL_R wStar hroot)
    · have hwre_ne : wStar.re ≠ 0 := by
        intro h0
        have hw0 : wStar = 0 := Complex.ext h0 him
        rw [hw0, norm_zero] at hwStar_norm; norm_num at hwStar_norm
      have hfac_ne : -((Nat.factorial M : ℝ) / (Nat.factorial d : ℝ)) ≠ 0 :=
        neg_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)))
      rw [hL_eq_sz, Polynomial.eval_mul, Polynomial.eval_C] at hroot
      have hsz_root : (szegoComp M Ga qInf).eval wStar.re = 0 :=
        (mul_eq_zero.mp hroot).resolve_left hfac_ne
      rw [hL_eq_sz, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C] at hder
      have hsz_der : (szegoComp M Ga qInf).derivative.eval wStar.re = 0 :=
        (mul_eq_zero.mp hder).resolve_left hfac_ne
      exact proof_lem_2_4_szego_simple (by omega) Ga qInf
        hGa_info.1 hGa_info.2.1 hGa_info.2.2.1 hGa_info.2.2.2
        hqInf_deg hqInf_R hmono wStar.re hwre_ne hsz_root hsz_der

private lemma continuous_rootPoly_coeff {d : ℕ} (k : ℕ) :
    Continuous (fun x : Fin d → ℝ => (rootPoly x).coeff k) := by
  have hprod : ∀ (S : Finset (Fin d)) (k : ℕ),
      Continuous (fun x : Fin d → ℝ => (∏ i ∈ S, (X - C (x i))).coeff k) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => intro k; simp only [Finset.prod_empty]; exact continuous_const
    | insert a S ha ih =>
      intro k
      simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine continuous_finsetSum _ fun pq _ => Continuous.mul ?_ (ih pq.2)
      rcases pq.1 with _ | _ | m
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
        exact (continuous_apply a).neg
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero]
        exact continuous_const
      · simp [Polynomial.coeff_X]; exact continuous_const
  exact hprod Finset.univ k

private noncomputable def gPathOf {d : ℕ} (r₀ r₁ : Fin (d - 1) → ℝ) (s : ℝ) : Polynomial ℝ :=
  (X + C (∑ i : Fin (d - 1), ((1 - s) * r₀ i + s * r₁ i))) *
    ∏ i : Fin (d - 1), (X - C ((1 - s) * r₀ i + s * r₁ i))

private lemma continuous_gPathOf_coeff {d : ℕ} (r₀ r₁ : Fin (d - 1) → ℝ) (k : ℕ) :
    Continuous (fun s : ℝ => (gPathOf r₀ r₁ s).coeff k) := by
  have hprod_cont : ∀ (S : Finset (Fin (d - 1))) (k : ℕ),
      Continuous (fun s : ℝ => (∏ i ∈ S, (X - C ((1 - s) * r₀ i + s * r₁ i))).coeff k) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => intro k; simp only [Finset.prod_empty]; exact continuous_const
    | insert a S ha ih =>
      intro k
      simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine continuous_finsetSum _ fun pq _ => Continuous.mul ?_ (ih pq.2)
      rcases pq.1 with _ | _ | m
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
        exact Continuous.neg (by fun_prop)
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero]
        exact continuous_const
      · simp [Polynomial.coeff_X]; exact continuous_const
  simp_rw [gPathOf, Polynomial.coeff_mul]
  refine continuous_finsetSum _ fun pq _ => Continuous.mul ?_ (hprod_cont Finset.univ pq.2)
  rcases pq.1 with _ | _ | m
  · simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
    refine continuous_finsetSum _ fun i _ => by fun_prop
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
    exact continuous_const
  · simp [Polynomial.coeff_X]; exact continuous_const

private lemma continuous_Tg_gPathOf_coeff {d : ℕ} (r₀ r₁ : Fin (d - 1) → ℝ) (k : ℕ) :
    Continuous (fun p : ℝ × (Fin d → ℝ) => (TgOp d d (gPathOf r₀ r₁ p.1) (rootPoly p.2)).coeff k) := by
  simp_rw [TgOp_coeff]
  split_ifs
  · exact continuous_const
  · unfold normCoeff
    refine Continuous.div_const ?_ _
    refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
    · exact Continuous.div_const ((continuous_gPathOf_coeff r₀ r₁ (d - (d - k))).comp continuous_fst) _
    · exact Continuous.div_const ((continuous_rootPoly_coeff (d - (d - k))).comp continuous_snd) _
  · exact continuous_const

private lemma tendsto_Tg_gPathOf_coeff {d : ℕ} (r₀ r₁ : Fin (d - 1) → ℝ)
    {sSeq : ℕ → ℝ} {sStar : ℝ} (hs : Tendsto sSeq atTop (𝓝 sStar))
    {xSeq : ℕ → Fin d → ℝ} {xStar : Fin d → ℝ} (hx : Tendsto xSeq atTop (𝓝 xStar)) (k : ℕ) :
    Tendsto (fun m => (TgOp d d (gPathOf r₀ r₁ (sSeq m)) (rootPoly (xSeq m))).coeff k) atTop
      (𝓝 ((TgOp d d (gPathOf r₀ r₁ sStar) (rootPoly xStar)).coeff k)) := by
  simp_rw [TgOp_coeff]
  split_ifs
  · exact tendsto_const_nhds
  · unfold normCoeff
    have hg := ((continuous_gPathOf_coeff r₀ r₁ (d - (d - k))).continuousAt.tendsto.comp hs).div_const
      (Nat.choose d (d - k) : ℝ)
    have hxv := ((continuous_rootPoly_coeff (d - (d - k))).continuousAt.tendsto.comp hx).div_const
      (Nat.choose d (d - k) : ℝ)
    exact ((tendsto_const_nhds.mul hg).mul hxv).div_const _
  · exact tendsto_const_nhds

/-- Core homotopy + blow-up theorem: for every `d ≥ 3` and every `g₁ ∈ int(H_{+,0,d})`,
`p_{g₁}` is hyperbolic with respect to `1`. -/
private theorem hookPolyPg_hyperbolic_of_inIntHPlus {d : ℕ} (hd : 3 ≤ d)
    (g₁ : Polynomial ℝ) (hg₁ : InIntHPlus d g₁) :
    IsHyperbolic (hookPolyPg d d g₁) (fun _ => 1) := by
  obtain ⟨g₀, hg₀_int, hg₀_pres⟩ := exists_ext_basepoint hd
  have ⟨_, _, _, r₀, hr₀_anti, hr₀_pos, hg₀_eq⟩ := hg₀_int
  have ⟨_, _, _, r₁, hr₁_anti, hr₁_pos, hg₁_eq⟩ := hg₁
  let rPath : ℝ → Fin (d - 1) → ℝ := fun s i => (1 - s) * r₀ i + s * r₁ i
  let gPath : ℝ → Polynomial ℝ := gPathOf r₀ r₁
  have hgPath_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, InIntHPlus d (gPath s) := by
    intro s hs
    have hr_anti : StrictAnti (rPath s) := by
      intro i j hij
      dsimp only [rPath]
      have h1 : (1 - s) * r₀ j ≤ (1 - s) * r₀ i := mul_le_mul_of_nonneg_left (hr₀_anti hij).le (by linarith [hs.2])
      by_cases hs0 : s = 0
      · subst hs0; simp [hr₀_anti hij]
      · have h2 : s * r₁ j < s * r₁ i := mul_lt_mul_of_pos_left (hr₁_anti hij) (lt_of_le_of_ne hs.1 (Ne.symm hs0))
        linarith
    have hr_pos : ∀ i, 0 < rPath s i := fun i => by
      dsimp only [rPath]
      by_cases hs0 : s = 0
      · subst hs0; simp [hr₀_pos i]
      · have h1 : 0 ≤ (1 - s) * r₀ i := mul_nonneg (by linarith [hs.2]) (hr₀_pos i).le
        have h2 : 0 < s * r₁ i := mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0)) (hr₁_pos i)
        linarith
    have ⟨hsum_y, hgPath_rp⟩ := rootPoly_snoc_sum_zero (by omega : 2 ≤ d) (rPath s)
    change gPath s = _ at hgPath_rp
    rw [hgPath_rp]
    exact ⟨rootPoly_mem_polyZeroSum (by omega) _ hsum_y, rootPoly_monic _, rootPoly_natDegree _,
      rPath s, hr_anti, hr_pos, hgPath_rp.symm⟩
  have hgPath0 : gPath 0 = g₀ := by rw [hg₀_eq]; simp [gPath, gPathOf]
  have hgPath1 : gPath 1 = g₁ := by rw [hg₁_eq]; simp [gPath, gPathOf]
  have hTg_cont : ∀ k : ℕ, Continuous (fun p : ℝ × (Fin d → ℝ) => (TgOp d d (gPath p.1) (rootPoly p.2)).coeff k) :=
    continuous_Tg_gPathOf_coeff r₀ r₁
  have hTg_monic_deg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin d → ℝ,
      (TgOp d d (gPath s) (rootPoly x)).Monic ∧ (TgOp d d (gPath s) (rootPoly x)).natDegree = d := by
    intro s hs x
    have hgs := hgPath_int s hs
    have htop : (TgOp d d (gPath s) (rootPoly x)).coeff d = 1 := by
      rw [TgOp_coeff, ite_eq_left le_rfl, Nat.sub_self, ite_eq_right (by omega)]
      unfold normCoeff
      have hg_top : (gPath s).coeff d = 1 := by rw [← hgs.2.2.1]; exact hgs.2.1.leadingCoeff
      have hx_top : (rootPoly x).coeff d = 1 := by
        have hlc := (rootPoly_monic x).leadingCoeff
        rwa [Polynomial.leadingCoeff, rootPoly_natDegree x] at hlc
      simp [hg_top, hx_top]
    have hdeg : (TgOp d d (gPath s) (rootPoly x)).natDegree = d :=
      le_antisymm (TgOp_natDegree_le d d _ _) (Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩
  let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ∀ τ ∈ Set.Icc 0 s, IsHyperbolic (hookPolyPg d d (gPath τ)) (fun _ => 1)}
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun τ hτ => ?_⟩
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    rw [hgPath0]
    have hg0_top : g₀.coeff d = 1 := by rw [← hg₀_int.2.2.1]; exact hg₀_int.2.1.leadingCoeff
    rw [hookPolyPg_hyperbolic_iff_preserver (by omega) hg₀_int.1 hg0_top]
    intro x hx_sum
    exact (hg₀_pres (rootPoly x) (rootPoly_mem_polyZeroSum (by omega) x hx_sum)
      (isRealRooted_prod Finset.univ _ (fun _ _ => isRealRooted_X_sub_C _))).2
  have hS_bdd : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  set sStar : ℝ := sSup S
  have hsStar_mem : sStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ (fun s hs => hs.1.2)⟩
  have hsStar_hyp : IsHyperbolic (hookPolyPg d d (gPath sStar)) (fun _ => 1) := by
    have hgs := hgPath_int sStar hsStar_mem
    have htop : (gPath sStar).coeff d = 1 := by rw [← hgs.2.2.1]; exact hgs.2.1.leadingCoeff
    rw [hookPolyPg_hyperbolic_iff_preserver (by omega) hgs.1 htop]
    intro x hx_sum
    by_cases hs0 : sStar = 0
    · rw [hs0]
      have h0h := h0_mem.2 0 ⟨le_rfl, le_rfl⟩
      rw [hgPath0] at h0h ⊢
      have hg0_top : g₀.coeff d = 1 := by rw [← hg₀_int.2.2.1]; exact hg₀_int.2.1.leadingCoeff
      exact (hookPolyPg_hyperbolic_iff_preserver (by omega) hg₀_int.1 hg0_top).mp h0h x hx_sum
    have hex_τ : ∀ m : ℕ, ∃ τ ∈ S, sStar - ((m : ℝ) + 1)⁻¹ < τ := fun m => by
      have hlt : sStar - ((m : ℝ) + 1)⁻¹ < sStar := by
        have : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity); linarith
      exact exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hlt
    choose τ hτS hτ_gt using hex_τ
    have hτ_lim : Tendsto τ atTop (𝓝 sStar) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m : ℕ => sStar - ((m : ℝ) + 1)⁻¹)
        (h := fun _ : ℕ => sStar) ?_ tendsto_const_nhds (fun m => (hτ_gt m).le) (fun m => le_csSup hS_bdd (hτS m))
      have h0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sub_zero] using tendsto_const_nhds (x := sStar).sub h0
    refine hurwitz_real_rooted_limit (d := d)
      (P := fun m => TgOp d d (gPath (τ m)) (rootPoly x))
      (fun m => TgOp_natDegree_le d d _ _) (TgOp_natDegree_le d d _ _)
      (fun m => ?_) (fun k _ => ?_)
    · have hτ_hyp := (hτS m).2 (τ m) ⟨(hτS m).1.1, le_rfl⟩
      have hτ_int := hgPath_int (τ m) (hτS m).1
      have hτ_top : (gPath (τ m)).coeff d = 1 := by rw [← hτ_int.2.2.1]; exact hτ_int.2.1.leadingCoeff
      exact (hookPolyPg_hyperbolic_iff_preserver (by omega) hτ_int.1 hτ_top).mp hτ_hyp x hx_sum
    · exact tendsto_Tg_gPathOf_coeff r₀ r₁ hτ_lim tendsto_const_nhds k
  suffices hsStar_eq : sStar = 1 by
    have hg1_eq : g₁ = gPath sStar := by rw [← hgPath1, hsStar_eq]
    rw [hg1_eq]; exact hsStar_hyp
  by_contra hne1
  have hsStar_lt : sStar < 1 := lt_of_le_of_ne hsStar_mem.2 hne1
  have hex_bad : ∀ m : ℕ, ∃ s ∈ Set.Ioc sStar (min 1 (sStar + ((m : ℝ) + 1)⁻¹)),
      ¬ IsHyperbolic (hookPolyPg d d (gPath s)) (fun _ => 1) := by
    intro m
    set u : ℝ := min 1 (sStar + ((m : ℝ) + 1)⁻¹)
    have hlt : sStar < u := lt_min hsStar_lt (by have : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity); linarith)
    by_contra hall
    push Not at hall
    have hu_mem : u ∈ S := by
      refine ⟨⟨le_trans hsStar_mem.1 hlt.le, min_le_left _ _⟩, fun τ hτ => ?_⟩
      by_cases hτs : τ ≤ sStar
      · rcases lt_or_eq_of_le hτs with hτlt | rfl
        · obtain ⟨s', hs'S, hτs'⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hτlt
          exact hs'S.2 τ ⟨hτ.1, hτs'.le⟩
        · exact hsStar_hyp
      · exact hall τ ⟨not_le.mp hτs, hτ.2⟩
    exact not_lt.mpr (le_csSup hS_bdd hu_mem) hlt
  choose sm hsm_mem hsm_bad using hex_bad
  have hsm_Icc : ∀ m, sm m ∈ Set.Icc (0 : ℝ) 1 := fun m =>
    ⟨le_trans hsStar_mem.1 (hsm_mem m).1.le, le_trans (hsm_mem m).2 (min_le_left _ _)⟩
  have hsm_lim : Tendsto sm atTop (𝓝 sStar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => sStar)
      (h := fun m : ℕ => sStar + ((m : ℝ) + 1)⁻¹) tendsto_const_nhds ?_
      (fun m => (hsm_mem m).1.le) (fun m => le_trans (hsm_mem m).2 (min_le_right _ _))
    have h0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [add_zero] using tendsto_const_nhds (x := sStar).add h0
  have hex_xt : ∀ m : ℕ, ∃ (x : Fin d → ℝ) (t : ℂ),
      ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ t.im ≠ 0 ∧
      Polynomial.aeval t (TgOp d d (gPath (sm m)) (rootPoly x)) = 0 := by
    intro m
    have hgs := hgPath_int (sm m) (hsm_Icc m)
    have htop : (gPath (sm m)).coeff d = 1 := by rw [← hgs.2.2.1]; exact hgs.2.1.leadingCoeff
    have hnot := mt (hookPolyPg_hyperbolic_iff_preserver (by omega) hgs.1 htop).mpr (hsm_bad m)
    push Not at hnot
    obtain ⟨x₀, hx₀_sum, hx₀_notR⟩ := hnot
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      subst h0
      have hrp0 : rootPoly (0 : Fin d → ℝ) = X ^ d := by simp [rootPoly]
      have hTg0 : TgOp d d (gPath (sm m)) (X ^ d) = X ^ d := by
        ext k
        rw [TgOp_coeff]
        by_cases hkd : k ≤ d
        · rw [ite_eq_left hkd]
          by_cases hk : k = d
          · subst hk; simp [normCoeff, htop]
          · by_cases h1 : d - k = 1
            · rw [ite_eq_left h1, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
            · rw [ite_eq_right h1, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
              unfold normCoeff
              rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
              simp
        · rw [ite_eq_right hkd, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
      rw [hrp0, hTg0] at hx₀_notR
      exact hx₀_notR (isRealRooted_pow isRealRooted_X d)
    have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    let x : Fin d → ℝ := fun i => ‖x₀‖⁻¹ * x₀ i
    have hx_norm : ‖x‖ = 1 := by
      change ‖‖x₀‖⁻¹ • x₀‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    have hx_sum : ∑ i, x i = 0 := by simp only [x, ← Finset.mul_sum, hx₀_sum, mul_zero]
    have hscale := TgOp_scale_rootPoly (n := d) (d := d) le_rfl (gPath (sm m)) x₀ (inv_ne_zero hnorm_pos.ne')
    have hx_notR : ¬ IsRealRooted (TgOp d d (gPath (sm m)) (rootPoly x)) := by
      intro hR
      rw [show x = fun i => ‖x₀‖⁻¹ * x₀ i from rfl, hscale, inv_inv] at hR
      have h2 : IsRealRooted ((TgOp d d (gPath (sm m)) (rootPoly x₀)).comp (C ‖x₀‖ * X)) := by
        have : (TgOp d d (gPath (sm m)) (rootPoly x₀)).comp (C ‖x₀‖ * X) =
            C ((‖x₀‖⁻¹ ^ d)⁻¹) * (C (‖x₀‖⁻¹ ^ d) * (TgOp d d (gPath (sm m)) (rootPoly x₀)).comp (C ‖x₀‖ * X)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero d (inv_ne_zero hnorm_pos.ne')), map_one, one_mul]
        rw [this]; exact isRealRooted_mul (isRealRooted_C _) hR
      rw [show C ‖x₀‖ * X = C ‖x₀‖ * X + C 0 by simp] at h2
      exact hx₀_notR ((isRealRooted_comp_linear hnorm_pos.ne').mp h2)
    have hPm_ne : TgOp d d (gPath (sm m)) (rootPoly x) ≠ 0 :=
      (hTg_monic_deg (sm m) (hsm_Icc m) x).1.ne_zero
    have hnotC := mt (isRealRooted_iff_complex_roots_real hPm_ne).mpr hx_notR
    push Not at hnotC
    obtain ⟨t, ht_root, ht_im⟩ := hnotC
    exact ⟨x, t, hx_norm, hx_sum, ht_im, ht_root⟩
  choose xm tm hxm_norm hxm_sum htm_im htm_root using hex_xt
  let Kx : Set (Fin d → ℝ) := {x | ‖x‖ = 1 ∧ ∑ i, x i = 0}
  have hKx_compact : IsCompact Kx := by
    have hclosed : IsClosed Kx :=
      (isClosed_eq continuous_norm continuous_const).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    have hbdd : Bornology.IsBounded Kx := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
      exact ⟨1, fun x hx => by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.1.le⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hKprod_compact : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Kx) := isCompact_Icc.prod hKx_compact
  have hcoeff_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ∀ k < d,
      |(TgOp d d (gPath (sm m)) (rootPoly (xm m))).coeff k| ≤ M := by
    have hex_k : ∀ k : Fin d, ∃ Mk : ℝ, 0 ≤ Mk ∧
        ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Kx,
          |(TgOp d d (gPath p.1) (rootPoly p.2)).coeff k.val| ≤ Mk := by
      intro k
      have hcont : ContinuousOn (fun p : ℝ × (Fin d → ℝ) =>
          |(TgOp d d (gPath p.1) (rootPoly p.2)).coeff k.val|) (Set.Icc (0 : ℝ) 1 ×ˢ Kx) :=
        (hTg_cont k.val).abs.continuousOn
      have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Kx).Nonempty := ⟨(sm 0, xm 0), hsm_Icc 0, hxm_norm 0, hxm_sum 0⟩
      obtain ⟨p₀, _, hp₀_max⟩ := hKprod_compact.exists_isMaxOn hne hcont
      exact ⟨|(TgOp d d (gPath p₀.1) (rootPoly p₀.2)).coeff k.val|, abs_nonneg _, fun p hp => hp₀_max hp⟩
    choose Mk hMk_nn hMk_le using hex_k
    refine ⟨∑ k : Fin d, Mk k, Finset.sum_nonneg fun k _ => hMk_nn k, fun m k hkd => ?_⟩
    exact le_trans (hMk_le ⟨k, hkd⟩ (sm m, xm m) ⟨hsm_Icc m, hxm_norm m, hxm_sum m⟩)
      (Finset.single_le_sum (fun j _ => hMk_nn j) (Finset.mem_univ (⟨k, hkd⟩ : Fin d)))
  obtain ⟨M, hM_nn, hM_le⟩ := hcoeff_bdd
  have htm_bdd : ∀ m, tm m ∈ Metric.closedBall (0 : ℂ) (1 + M) := fun m => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact cauchy_root_bound (hTg_monic_deg (sm m) (hsm_Icc m) (xm m)).1
      (hTg_monic_deg (sm m) (hsm_Icc m) (xm m)).2 hM_nn (hM_le m) (htm_root m)
  have hcompact_xt : IsCompact (Kx ×ˢ Metric.closedBall (0 : ℂ) (1 + M)) :=
    hKx_compact.prod (isCompact_closedBall (0 : ℂ) (1 + M))
  obtain ⟨⟨xStar, ξStar⟩, ⟨hxStar_mem, _⟩, ψ, hψ_mono, hψ_lim⟩ :=
    hcompact_xt.tendsto_subseq (x := fun m => (xm m, tm m)) (fun m => ⟨⟨hxm_norm m, hxm_sum m⟩, htm_bdd m⟩)
  have hxStar_lim : Tendsto (fun m => xm (ψ m)) atTop (𝓝 xStar) :=
    continuous_fst.continuousAt.tendsto.comp hψ_lim
  have hξStar_lim : Tendsto (fun m => tm (ψ m)) atTop (𝓝 ξStar) :=
    continuous_snd.continuousAt.tendsto.comp hψ_lim
  have hsmψ_lim : Tendsto (fun m => sm (ψ m)) atTop (𝓝 sStar) := hsm_lim.comp hψ_mono.tendsto_atTop
  set gStar : Polynomial ℝ := gPath sStar
  set PStar : Polynomial ℝ := TgOp d d gStar (rootPoly xStar)
  have hPψ_lim : ∀ k ≤ d,
      Tendsto (fun m => (TgOp d d (gPath (sm (ψ m))) (rootPoly (xm (ψ m)))).coeff k) atTop
        (𝓝 (PStar.coeff k)) := fun k _ =>
    tendsto_Tg_gPathOf_coeff r₀ r₁ hsmψ_lim hxStar_lim k
  have hhurw := hurwitz_nonreal_limit (d := d)
    (P := fun m => TgOp d d (gPath (sm (ψ m))) (rootPoly (xm (ψ m))))
    (L := PStar)
    (fun m => TgOp_natDegree_le d d _ _) (TgOp_natDegree_le d d _ _) hPψ_lim
    (fun m => htm_im (ψ m)) (fun m => htm_root (ψ m)) hξStar_lim
  have hPStar_real : IsRealRooted PStar := by
    have hgs := hgPath_int sStar hsStar_mem
    have htop : gStar.coeff d = 1 := by rw [← hgs.2.2.1]; exact hgs.2.1.leadingCoeff
    exact (hookPolyPg_hyperbolic_iff_preserver (by omega) hgs.1 htop).mp hsStar_hyp xStar hxStar_mem.2
  have hPStar_ne : PStar ≠ 0 := (hTg_monic_deg sStar hsStar_mem xStar).1.ne_zero
  have hξ_real : ξStar.im = 0 ∧ PStar.eval ξStar.re = 0 ∧ PStar.derivative.eval ξStar.re = 0 := by
    rcases hhurw with ⟨him, hroot⟩ | hmult
    · exact absurd ((isRealRooted_iff_complex_roots_real hPStar_ne).mp hPStar_real ξStar hroot) him
    · exact hmult
  by_cases hξ0 : ξStar.re ≠ 0
  · have hxStar_ne : xStar ≠ 0 := by
      intro h0; have := hxStar_mem.1; rw [h0, norm_zero] at this; norm_num at this
    exact nonzero_root_simple_of_hyperbolic hd (hgPath_int sStar hsStar_mem) hsStar_hyp
      hxStar_mem.2 hxStar_ne hξ0 hξ_real.2.1 hξ_real.2.2
  · push Not at hξ0
    have hξStar_zero : ξStar = 0 := Complex.ext hξ0 hξ_real.1
    exact homotopy_step3_blowup_at_zero hd (hgPath_int sStar hsStar_mem)
      (fun k _ => (continuous_gPathOf_coeff r₀ r₁ k).continuousAt.tendsto.comp hsmψ_lim)
      hxStar_mem.1 hxStar_mem.2 hxStar_lim
      (fun m => htm_im (ψ m)) (fun m => htm_root (ψ m)) (hξStar_zero ▸ hξStar_lim)

/-! ### Section 3: Density (`InIntHPlus → InHPlus`, Degree-`n` Zero-Sum Approximation) & Theorems 1.1 and 1.4 -/

private lemma approx_polyZeroSum_by_full_deg {n : ℕ} (hn : 2 ≤ n)
    {f : Polynomial ℝ} (hf_zs : f ∈ polyZeroSum n) (hf_R : IsRealRooted f)
    {d : ℕ} (T : Polynomial ℝ → Polynomial ℝ)
    (hT_lin : ∀ (c : ℝ) (p : Polynomial ℝ), T (C c * p) = C c * T p)
    (hT_deg : ∀ p, (T p).natDegree ≤ d)
    (hT_cont : ∀ (P : ℕ → Polynomial ℝ) (L : Polynomial ℝ),
      (∀ k ≤ n, Tendsto (fun m => (P m).coeff k) atTop (𝓝 (L.coeff k))) →
      ∀ k ≤ d, Tendsto (fun m => (T (P m)).coeff k) atTop (𝓝 ((T L).coeff k)))
    (hfull : ∀ x : Fin n → ℝ, ∑ i, x i = 0 → IsRealRooted (T (rootPoly x))) :
    IsRealRooted (T f) := by
  by_cases hf0 : f = 0
  · subst hf0
    have h0 : T 0 = 0 := by have := hT_lin 0 0; simpa using this
    rw [h0]; exact isRealRooted_zero
  have hf_deg_le : f.natDegree ≤ n := ((polyZeroSum_iff (by omega)).mp hf_zs).1
  have hf_c1 : f.coeff (n - 1) = 0 := ((polyZeroSum_iff (by omega)).mp hf_zs).2
  by_cases hf_deg_eq : f.natDegree = n
  · obtain ⟨x, hfac, _, _, _⟩ := real_rooted_eq_leadingCoeff_mul_rootPoly hf_deg_eq hf_R
    have hx_sum : ∑ i : Fin n, x i = 0 := by
      have h1 := congrArg (fun p => p.coeff (n - 1)) hfac
      rw [hf_c1, Polynomial.coeff_C_mul, rootPoly_coeff_eq_esymm x (by omega : 1 ≤ n), esymm_one_eval] at h1
      have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
      rcases mul_eq_zero.mp h1.symm with h0 | h0
      · exact absurd h0 hlc
      · linarith
    rw [hfac, hT_lin]
    exact isRealRooted_mul (isRealRooted_C _) (hfull x hx_sum)
  · set k : ℕ := f.natDegree
    have hk_le : k ≤ n - 2 := by
      have hne1 : k ≠ n - 1 := by
        intro heq
        have hlc : f.coeff (n - 1) ≠ 0 := heq ▸ Polynomial.leadingCoeff_ne_zero.mpr hf0
        exact hlc hf_c1
      omega
    set m : ℕ := n - k
    have hm2 : 2 ≤ m := by omega
    set s : ℝ := f.roots.sum
    let eps : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
    have heps_pos : ∀ j, 0 < eps j := fun j => inv_pos.mpr (by positivity)
    have heps_lim : Tendsto eps atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let Qj : ℕ → Polynomial ℝ := fun j =>
      (1 - C (eps j) * X) ^ (m - 1) * (C (((m - 1 : ℕ) : ℝ) + eps j * s) + C (eps j) * X)
    let fj : ℕ → Polynomial ℝ := fun j => f * Qj j
    have hQj_deg : ∀ j, (Qj j).natDegree = m := fun j => by
      have h1_deg : (1 - C (eps j) * X : Polynomial ℝ).natDegree = 1 := by
        have : (1 - C (eps j) * X : Polynomial ℝ) = C (-eps j) * X + C 1 := by simp [map_neg]; ring
        rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr (heps_pos j).ne'), Polynomial.natDegree_X]
        · rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr (heps_pos j).ne'), Polynomial.natDegree_X,
            Polynomial.natDegree_C]; omega
      have h2_deg : (C (((m - 1 : ℕ) : ℝ) + eps j * s) + C (eps j) * X : Polynomial ℝ).natDegree = 1 := by
        rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_C_mul (heps_pos j).ne', Polynomial.natDegree_X]
        · rw [Polynomial.natDegree_C_mul (heps_pos j).ne', Polynomial.natDegree_X,
            Polynomial.natDegree_C]; omega
      have h1_ne : (1 - C (eps j) * X : Polynomial ℝ) ≠ 0 := by intro h0; rw [h0] at h1_deg; simp at h1_deg
      have h2_ne : (C (((m - 1 : ℕ) : ℝ) + eps j * s) + C (eps j) * X : Polynomial ℝ) ≠ 0 := by
        intro h0; rw [h0] at h2_deg; simp at h2_deg
      rw [Polynomial.natDegree_mul (pow_ne_zero _ h1_ne) h2_ne, Polynomial.natDegree_pow, h1_deg, h2_deg]
      omega
    have hQj_ne : ∀ j, Qj j ≠ 0 := fun j h0 => by have := hQj_deg j; rw [h0] at this; simp at this; omega
    have hfj_deg : ∀ j, (fj j).natDegree = n := fun j => by
      rw [Polynomial.natDegree_mul hf0 (hQj_ne j), hQj_deg j]; omega
    have hfj_R : ∀ j, IsRealRooted (fj j) := fun j => by
      refine isRealRooted_mul hf_R (isRealRooted_mul (isRealRooted_pow ?_ _) ?_)
      · have : (1 - C (eps j) * X : Polynomial ℝ) = C (-eps j) * X - C (-1) := by simp [map_neg]; ring
        rw [this]; exact isRealRooted_C_mul_X_sub_C _ _
      · have : (C (((m - 1 : ℕ) : ℝ) + eps j * s) + C (eps j) * X : Polynomial ℝ) =
            C (eps j) * X - C (-(((m - 1 : ℕ) : ℝ) + eps j * s)) := by simp [map_neg]; ring
        rw [this]; exact isRealRooted_C_mul_X_sub_C _ _
    have hfj_roots_sum : ∀ j, (fj j).roots.sum = 0 := fun j => by
      have he := (heps_pos j).ne'
      have h1 : (1 - C (eps j) * X : Polynomial ℝ) = C (-eps j) * (X - C (eps j)⁻¹) := by
        rw [mul_sub, ← map_mul, neg_mul, mul_inv_cancel₀ he]
        simp only [map_neg, map_one]; ring
      have h2 : (C (((m - 1 : ℕ) : ℝ) + eps j * s) + C (eps j) * X : Polynomial ℝ) =
          C (eps j) * (X - C (-(((m - 1 : ℕ) : ℝ) / eps j + s))) := by
        rw [mul_sub, ← map_mul, mul_neg, mul_add, mul_div_cancel₀ _ he]
        simp only [map_neg, map_add]; ring
      have hQj_fac : Qj j = C ((-eps j) ^ (m - 1) * eps j) *
          ((X - C (eps j)⁻¹) ^ (m - 1) * (X - C (-(((m - 1 : ℕ) : ℝ) / eps j + s)))) := by
        simp only [Qj, h1, h2, mul_pow, ← map_pow, map_mul]; ring
      have hprod_ne : (X - C (eps j)⁻¹) ^ (m - 1) *
          (X - C (-(((m - 1 : ℕ) : ℝ) / eps j + s))) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)
      rw [show fj j = f * Qj j from rfl, Polynomial.roots_mul (mul_ne_zero hf0 (hQj_ne j)),
        Multiset.sum_add, hQj_fac, roots_C_mul (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr he)) he),
        Polynomial.roots_mul hprod_ne, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
        Polynomial.roots_X_sub_C, Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_singleton,
        Multiset.sum_singleton, nsmul_eq_mul]
      change s + (((m - 1 : ℕ) : ℝ) * (eps j)⁻¹ + -(((m - 1 : ℕ) : ℝ) / eps j + s)) = 0
      rw [div_eq_mul_inv]; ring
    have hTfj_R : ∀ j, IsRealRooted (T (fj j)) := fun j => by
      obtain ⟨x, hfac, _, _, hsum_x⟩ := real_rooted_eq_leadingCoeff_mul_rootPoly (hfj_deg j) (hfj_R j)
      rw [hfac, hT_lin]
      exact isRealRooted_mul (isRealRooted_C _) (hfull x (hsum_x.trans (hfj_roots_sum j)))
    have hQj_lim : ∀ r : ℕ, Tendsto (fun j => (Qj j).coeff r) atTop (𝓝 ((C ((m - 1 : ℕ) : ℝ)).coeff r)) := by
      have hpow_lim : ∀ (p : ℕ) (r : ℕ),
          Tendsto (fun j => ((1 - C (eps j) * X : Polynomial ℝ) ^ p).coeff r) atTop (𝓝 ((1 : Polynomial ℝ).coeff r)) := by
        intro p
        induction p with
        | zero => intro r; simp
        | succ p ih =>
          intro r
          simp_rw [pow_succ, Polynomial.coeff_mul]
          have h1 : (1 : Polynomial ℝ).coeff r =
              ∑ pq ∈ Finset.antidiagonal r, (1 : Polynomial ℝ).coeff pq.1 * (1 : Polynomial ℝ).coeff pq.2 := by
            rw [← Polynomial.coeff_mul, mul_one]
          rw [h1]
          refine tendsto_finsetSum _ fun pq _ => (ih pq.1).mul ?_
          rcases pq.2 with _ | _ | u
          · simp
          · simp only [Polynomial.coeff_sub, Polynomial.coeff_one, show (1 : ℕ) ≠ 0 by decide,
              ↓reduceIte, Polynomial.coeff_C_mul_X, zero_sub]
            simpa using heps_lim.neg
          · simp
      intro r
      simp_rw [Qj, Polynomial.coeff_mul]
      have h1 : (C ((m - 1 : ℕ) : ℝ)).coeff r =
          ∑ pq ∈ Finset.antidiagonal r, (1 : Polynomial ℝ).coeff pq.1 * (C ((m - 1 : ℕ) : ℝ)).coeff pq.2 := by
        rw [← Polynomial.coeff_mul, one_mul]
      rw [h1]
      refine tendsto_finsetSum _ fun pq _ => (hpow_lim (m - 1) pq.1).mul ?_
      rcases pq.2 with _ | _ | u
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
          show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero]
        simpa using tendsto_const_nhds.add (heps_lim.mul tendsto_const_nhds)
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X,
          ↓reduceIte, zero_add]
        exact heps_lim
      · simp
    have hfj_lim : ∀ r ≤ n, Tendsto (fun j => (fj j).coeff r) atTop
        (𝓝 ((C ((m - 1 : ℕ) : ℝ) * f).coeff r)) := fun r _ => by
      rw [show C ((m - 1 : ℕ) : ℝ) * f = f * C ((m - 1 : ℕ) : ℝ) by ring]
      simp_rw [fj, Polynomial.coeff_mul]
      exact tendsto_finsetSum _ fun pq _ => tendsto_const_nhds.mul (hQj_lim pq.2)
    have hscaled_R : IsRealRooted (T (C ((m - 1 : ℕ) : ℝ) * f)) :=
      hurwitz_real_rooted_limit (d := d) (fun j => hT_deg (fj j)) (hT_deg _) hTfj_R
        (hT_cont fj (C ((m - 1 : ℕ) : ℝ) * f) hfj_lim)
    rw [hT_lin] at hscaled_R
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : T f = C (((m - 1 : ℕ) : ℝ)⁻¹) * (C ((m - 1 : ℕ) : ℝ) * T f) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm1_ne, map_one, one_mul]
    rw [this]
    exact isRealRooted_mul (isRealRooted_C _) hscaled_R

private lemma preserver_of_inHPlus {d : ℕ} (hd : 3 ≤ d) (g : Polynomial ℝ) (hg : InHPlus d g) :
    IsZeroSumPreserver d d (TgOp d d g) := by
  obtain ⟨hg_zs, hg_monic, hg_deg, r, hr_nn, hg_eq⟩ := hg
  let l := (List.ofFn r).mergeSort (fun a b => decide (b ≤ a))
  have hl_perm : l.Perm (List.ofFn r) := List.mergeSort_perm _ _
  have hl_len : l.length = d - 1 := by rw [hl_perm.length_eq, List.length_ofFn]
  have hl_sorted : l.Pairwise (fun a b => b ≤ a) := by
    have h1 := List.pairwise_mergeSort (le := fun a b : ℝ => decide (b ≤ a))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => (le_total b a).elim
        (fun h => Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h)))
        (fun h => Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h))))
      (List.ofFn r)
    exact h1.imp (fun h => of_decide_eq_true h)
  let rS : Fin (d - 1) → ℝ := fun i => l.get ⟨i.val, by omega⟩
  have hrS_anti : Antitone rS := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hl_sorted ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt
  have hrS_nn : ∀ i, 0 ≤ rS i := fun i => by
    have hmem : rS i ∈ List.ofFn r := hl_perm.subset (List.get_mem l ⟨i.val, by omega⟩)
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
    rw [← hj]; exact hr_nn j
  have hsum_rS : ∑ i : Fin (d - 1), rS i = ∑ i : Fin (d - 1), r i := by
    have h1 : (List.ofFn r).sum = ∑ i : Fin (d - 1), r i := by rw [List.sum_ofFn]
    have h2 : l.sum = ∑ i : Fin (d - 1), rS i := by
      rw [list_sum_eq_fin_sum l]
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => rfl)
    rw [← h2, ← h1]; exact hl_perm.sum_eq
  have hprod_rS : (∏ i : Fin (d - 1), (X - C (rS i))) = ∏ i : Fin (d - 1), (X - C (r i)) := by
    have h1 : ((List.ofFn r).map (fun a => X - C a)).prod = ∏ i : Fin (d - 1), (X - C (r i)) := by
      rw [List.map_ofFn, List.prod_ofFn]; rfl
    have h2 : (l.map (fun a => X - C a)).prod = ∏ i : Fin (d - 1), (X - C (rS i)) := by
      rw [list_prod_eq_fin_prod]
      refine Finset.prod_bij (fun i _ => ⟨i.val, by simpa [hl_len] using i.isLt⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by simp [hl_len]⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp [rS])
    rw [← h2, ← h1]; exact (hl_perm.map _).prod_eq
  let rm : ℕ → Fin (d - 1) → ℝ := fun m i => rS i + ((d - i.val : ℕ) : ℝ) / ((m : ℝ) + 1)
  let gm : ℕ → Polynomial ℝ := fun m =>
    (X + C (∑ i : Fin (d - 1), rm m i)) * ∏ i : Fin (d - 1), (X - C (rm m i))
  have hgm_int : ∀ m, InIntHPlus d (gm m) := fun m => by
    have hrm_anti : StrictAnti (rm m) := by
      intro i j hij
      dsimp only [rm]
      have h1 : rS j ≤ rS i := hrS_anti hij.le
      have h2 : ((d - j.val : ℕ) : ℝ) < ((d - i.val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : d - j.val < d - i.val)
      have h3 : ((d - j.val : ℕ) : ℝ) / ((m : ℝ) + 1) < ((d - i.val : ℕ) : ℝ) / ((m : ℝ) + 1) :=
        div_lt_div_of_pos_right h2 (by positivity)
      linarith
    have hrm_pos : ∀ i, 0 < rm m i := fun i => by
      dsimp only [rm]
      have h1 : 0 ≤ rS i := hrS_nn i
      have h2 : 0 < ((d - i.val : ℕ) : ℝ) / ((m : ℝ) + 1) :=
        div_pos (by exact_mod_cast (by omega : 0 < d - i.val)) (by positivity)
      linarith
    have ⟨hsum_y, hgm_rp⟩ := rootPoly_snoc_sum_zero (by omega : 2 ≤ d) (rm m)
    change gm m = _ at hgm_rp
    rw [hgm_rp]
    exact ⟨rootPoly_mem_polyZeroSum (by omega) _ hsum_y, rootPoly_monic _, rootPoly_natDegree _,
      rm m, hrm_anti, hrm_pos, hgm_rp.symm⟩
  have hrm_lim : ∀ i, Tendsto (fun m => rm m i) atTop (𝓝 (rS i)) := fun i => by
    have h0 : Tendsto (fun m : ℕ => ((d - i.val : ℕ) : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rm, add_zero] using tendsto_const_nhds (x := rS i).add h0
  have hgm_lim : ∀ k : ℕ, Tendsto (fun m => (gm m).coeff k) atTop (𝓝 (g.coeff k)) := by
    have hprod_lim : ∀ (S : Finset (Fin (d - 1))) (k : ℕ),
        Tendsto (fun m => (∏ i ∈ S, (X - C (rm m i))).coeff k) atTop
          (𝓝 ((∏ i ∈ S, (X - C (rS i))).coeff k)) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => intro k; simp
      | insert a S ha ih =>
        intro k
        simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
        refine tendsto_finsetSum _ fun pq _ => Tendsto.mul ?_ (ih pq.2)
        rcases pq.1 with _ | _ | u
        · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
          exact (hrm_lim a).neg
        · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero]
          exact tendsto_const_nhds
        · simp [Polynomial.coeff_X]
    intro k
    rw [hg_eq, ← hsum_rS, ← hprod_rS]
    simp_rw [gm, Polynomial.coeff_mul]
    refine tendsto_finsetSum _ fun pq _ => Tendsto.mul ?_ (hprod_lim Finset.univ pq.2)
    rcases pq.1 with _ | _ | u
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
      exact tendsto_finsetSum _ fun i _ => hrm_lim i
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
      exact tendsto_const_nhds
    · simp [Polynomial.coeff_X]
  have hfull : ∀ x : Fin d → ℝ, ∑ i, x i = 0 → IsRealRooted (TgOp d d g (rootPoly x)) := by
    intro x hx_sum
    refine hurwitz_real_rooted_limit (d := d)
      (P := fun m => TgOp d d (gm m) (rootPoly x))
      (fun m => TgOp_natDegree_le d d _ _) (TgOp_natDegree_le d d _ _)
      (fun m => ?_) (fun k _ => ?_)
    · have hhyp := hookPolyPg_hyperbolic_of_inIntHPlus hd (gm m) (hgm_int m)
      have htop : (gm m).coeff d = 1 := by rw [← (hgm_int m).2.2.1]; exact (hgm_int m).2.1.leadingCoeff
      exact (hookPolyPg_hyperbolic_iff_preserver (by omega) (hgm_int m).1 htop).mp hhyp x hx_sum
    · simp_rw [TgOp_coeff]
      split_ifs
      · exact tendsto_const_nhds
      · unfold normCoeff
        exact (((tendsto_const_nhds.mul ((hgm_lim (d - (d - k))).div_const _)).mul tendsto_const_nhds).div_const _)
  intro f hf_zs hf_R
  refine ⟨TgOp_mem_polyZeroSum (by omega) g f, ?_⟩
  refine approx_polyZeroSum_by_full_deg (by omega) hf_zs hf_R (TgOp d d g)
    (fun c p => by
      have := TgOp_smul_right d d g c p
      simpa [Polynomial.smul_eq_C_mul] using this)
    (fun p => TgOp_natDegree_le d d g p)
    (fun P L hP k _ => by
      simp_rw [TgOp_coeff]
      split_ifs with hkd
      · exact tendsto_const_nhds
      · unfold normCoeff
        exact ((tendsto_const_nhds.mul ((hP (d - (d - k)) (by omega)).div_const _)).div_const _))
    hfull

/-- Theorem 1.1: Resolution of Blekherman–Lindberg–Shu Conjecture 2.1 and degree-loss
classification for all `n ≥ d ≥ 1`. -/
theorem proof_thm_1_1_main
    {n d : ℕ} (hd : 1 ≤ d) (hnd : d ≤ n) :
    (∀ γ : ℕ → ℝ, γ 0 ≠ 0 →
      (IsZeroSumPreserver n d (diagOp n d γ) ↔
        HasOneSideAtLeastSubOne d (diagOp n d γ (g0Minus n)))) ∧
    (∀ p : MvPolynomial (Fin n) ℝ, IsHookShaped n d p →
      MvPolynomial.eval (fun _ => 1) p ≠ 0 →
      (IsHyperbolic p (fun _ => 1) ↔
        HasOneSideAtLeastSubOne d
          (slicePoly p (fun i => (if i.val = 0 then (1 : ℝ) else 0) - (n : ℝ)⁻¹)
            (fun _ => 1)))) ∧
    (∀ γ : ℕ → ℝ, γ 0 = 0 →
      (IsZeroSumPreserver n d (diagOp n d γ) ↔
        HasAllFiniteRootsOneSide (diagOp n d γ (g0Minus n)))) := by
  have hpart1 : ∀ γ : ℕ → ℝ, γ 0 ≠ 0 →
      (IsZeroSumPreserver n d (diagOp n d γ) ↔
        HasOneSideAtLeastSubOne d (diagOp n d γ (g0Minus n))) := by
    intro γ hγ0
    set g := diagOp n d γ (g0Minus n)
    have hg_top : g.coeff d = γ 0 := by
      dsimp only [g]
      rw [diagOp_coeff, ite_eq_left le_rfl, Nat.sub_self, ite_eq_right (by omega), Nat.sub_zero,
        show (g0Minus n).coeff n = 1 by simpa using g0Minus_coeff (by omega) (Nat.zero_le n), mul_one]
    have hg_deg : g.natDegree = d :=
      le_antisymm (diagOp_natDegree_le n d γ _) (Polynomial.le_natDegree_of_ne_zero (by rw [hg_top]; exact hγ0))
    have hg_zs : g ∈ polyZeroSum d := diagOp_mem_polyZeroSum hd γ _
    by_cases hd1 : d = 1
    · subst hd1
      constructor
      · intro hpres
        have hR : IsRealRooted g := (hpres (g0Minus n) (g0Minus_mem_polyZeroSum (by omega)) (g0Minus_isRealRooted n)).2
        exact ⟨hg_deg, hR, Or.inl (by simp)⟩
      · intro _ f _ _
        exact ⟨diagOp_mem_polyZeroSum le_rfl γ f, isRealRooted_of_natDegree_le_one (diagOp_natDegree_le n 1 γ f)⟩
    have hd2 : 2 ≤ d := by omega
    constructor
    · intro hpres
      have hg_R : IsRealRooted g :=
        (hpres (g0Minus n) (g0Minus_mem_polyZeroSum (by omega)) (g0Minus_isRealRooted n)).2
      refine ⟨hg_deg, hg_R, ?_⟩
      by_cases hγ2 : γ 2 = 0
      · left
        have hc1 : g.coeff (d - 1) = 0 := ((polyZeroSum_iff hd).mp hg_zs).2
        have hc2 : g.coeff (d - 2) = 0 := by
          dsimp only [g]
          rw [diagOp_coeff, ite_eq_left (by omega), show d - (d - 2) = 2 by omega, ite_eq_right (by omega),
            hγ2, zero_mul]
        have hall0 := all_roots_zero_of_coeff_sub1_sub2_zero hd2 hg_deg hg_R hc1 hc2
        have hfilt : g.roots.filter (fun r => 0 ≤ r) = g.roots :=
          Multiset.filter_eq_self.mpr fun r hr => (hall0 r hr).symm ▸ le_rfl
        rw [hfilt, isRealRooted_iff_card_roots.mp hg_R, hg_deg]
        omega
      · let ftest : Polynomial ℝ := X ^ (n - 2) * ((X - 1) * (X + 1))
        have hftest_eq : ftest = X ^ n - X ^ (n - 2) := by
          have : (X - 1 : Polynomial ℝ) * (X + 1) = X ^ 2 - 1 := by ring
          simp only [ftest, this, mul_sub, mul_one, ← pow_add, show n - 2 + 2 = n by omega]
        have hftest_zs : ftest ∈ polyZeroSum n := by
          rw [polyZeroSum_iff (by omega), hftest_eq]
          refine ⟨le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp)), ?_⟩
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
            ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
        have hftest_R : IsRealRooted ftest :=
          isRealRooted_mul (isRealRooted_pow isRealRooted_X _)
            (isRealRooted_mul (by simpa using isRealRooted_X_sub_C 1) (by simpa using isRealRooted_X_add_C 1))
        have hTtest_R : IsRealRooted (diagOp n d γ ftest) := (hpres ftest hftest_zs hftest_R).2
        have hTtest_eq : diagOp n d γ ftest = X ^ (d - 2) * (C (γ 0) * X ^ 2 + C (-γ 2)) := by
          have hrhs : X ^ (d - 2) * (C (γ 0) * X ^ 2 + C (-γ 2)) =
              C (γ 0) * X ^ d + C (-γ 2) * X ^ (d - 2) := by
            rw [mul_add, mul_left_comm (X ^ (d - 2)) (C (γ 0)), ← pow_add,
              show d - 2 + 2 = d by omega, mul_comm (X ^ (d - 2)) (C (-γ 2))]
          rw [hrhs]
          ext m
          rw [diagOp_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
            hftest_eq]
          by_cases hmd : m ≤ d
          · rw [ite_eq_left hmd]
            by_cases hmd0 : m = d
            · subst hmd0
              rw [Nat.sub_self, ite_eq_right (by omega), Nat.sub_zero, Polynomial.coeff_sub,
                Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, ite_eq_left rfl, ite_eq_right (by omega),
                sub_zero, mul_one, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
            · by_cases hmd2 : m = d - 2
              · subst hmd2
                rw [show d - (d - 2) = 2 by omega, ite_eq_right (by omega), Polynomial.coeff_sub,
                  Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, ite_eq_right (by omega), ite_eq_left rfl,
                  zero_sub, mul_neg_one, ite_eq_right (by omega), ite_eq_left rfl, zero_add]
              · by_cases h1 : d - m = 1
                · rw [ite_eq_left h1, ite_eq_right hmd0, ite_eq_right hmd2, add_zero]
                · rw [ite_eq_right h1, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
                    ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero,
                    ite_eq_right hmd0, ite_eq_right hmd2, add_zero]
          · rw [ite_eq_right hmd, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
        rw [hTtest_eq] at hTtest_R
        have hquad_ne : C (γ 0) * X ^ 2 + C (-γ 2) ≠ 0 := by
          intro h0; have := congrArg (fun p => p.coeff 0) h0; simp at this; exact hγ2 this
        have hquad_R : IsRealRooted (C (γ 0) * X ^ 2 + C (-γ 2)) :=
          isRealRooted_of_dvd (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hquad_ne)
            (dvd_mul_left _ _) hTtest_R
        have hγ02_pos : 0 < γ 0 * γ 2 := by
          by_contra hle
          have hneg : γ 0 * (-γ 2) > 0 := by
            have hne : γ 0 * γ 2 ≠ 0 := mul_ne_zero hγ0 hγ2
            have : γ 0 * γ 2 < 0 := lt_of_le_of_ne (not_lt.mp hle) hne
            linarith
          exact not_isRealRooted_C_mul_X_pow_add_C le_rfl hγ0 (neg_ne_zero.mpr hγ2) (fun _ => hneg) hquad_R
        let sgn0 : ℝ := if 0 < γ 0 then 1 else -1
        have hsgn0_val : sgn0 = 1 ∨ sgn0 = -1 := by unfold sgn0; split_ifs <;> simp
        have hsgn0_pos : 0 < sgn0 * γ 0 := by
          unfold sgn0; split_ifs with h
          · linarith
          · have : γ 0 < 0 := lt_of_le_of_ne (not_lt.mp h) hγ0; linarith
        have hsgn0_γ2 : 0 < sgn0 * γ 2 := by
          have : 0 < (sgn0 * γ 0) * (γ 0 * γ 2) := mul_pos hsgn0_pos hγ02_pos
          have heq : (sgn0 * γ 0) * (γ 0 * γ 2) = (γ 0) ^ 2 * (sgn0 * γ 2) := by ring
          rw [heq] at this
          exact pos_of_mul_pos_right this (sq_pos_of_ne_zero hγ0).le
        have hcard_g : g.roots.card = d := by rw [isRealRooted_iff_card_roots.mp hg_R, hg_deg]
        rcases polya_schur_diag_signs hd2 hnd γ hpres with ⟨σ, hσ_val, hσ⟩ | ⟨σ, hσ_val, hσ⟩
        · have hσ_eq : σ = sgn0 := by
            have h2 := hσ 2 le_rfl hd2
            rcases hσ_val with rfl | rfl <;> rcases hsgn0_val with h | h <;> rw [h] at hsgn0_γ2 ⊢ <;>
              linarith
          subst hσ_eq
          left
          let G := C (sgn0 * (-1 : ℝ) ^ d) * g.comp (-X)
          have hG_deg : G.natDegree ≤ d :=
            le_trans (Polynomial.natDegree_C_mul_le _ _)
              (le_trans Polynomial.natDegree_comp_le (by simp [hg_deg]))
          have hG_c0 : 0 < G.coeff d := by
            simp only [G, Polynomial.coeff_C_mul, coeff_comp_neg_X, hg_top]
            have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
            have heq : sgn0 * (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d * γ 0) = sgn0 * γ 0 := by
              calc sgn0 * (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d * γ 0)
                  = (sgn0 * γ 0) * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) := by ring
                _ = sgn0 * γ 0 := by rw [hsq, mul_one]
            rw [heq]; exact hsgn0_pos
          have hG_c1 : G.coeff (d - 1) = 0 := by
            simp only [G, Polynomial.coeff_C_mul, coeff_comp_neg_X, ((polyZeroSum_iff hd).mp hg_zs).2,
              mul_zero]
          have hG_rest : ∀ k, 2 ≤ k → k ≤ d → G.coeff (d - k) ≤ 0 := fun k hk2 hkd => by
            simp only [G, Polynomial.coeff_C_mul, coeff_comp_neg_X]
            dsimp only [g]
            rw [diagOp_coeff, ite_eq_left (Nat.sub_le d k), Nat.sub_sub_self hkd, ite_eq_right (by omega),
              g0Minus_coeff (by omega) (le_trans hkd hnd)]
            have hpow : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ k = 1 := by
              rw [← pow_add, ← pow_add, show d + (d - k) + k = 2 * d by omega, pow_mul]; norm_num
            have hrew : sgn0 * (-1 : ℝ) ^ d * ((-1 : ℝ) ^ (d - k) *
                (γ k * ((-1 : ℝ) ^ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ)))) =
                ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ k) *
                  (sgn0 * γ k) * (1 - (k : ℝ)) * (Nat.choose n k : ℝ) := by ring
            rw [hrew, hpow, one_mul]
            have h1 : 0 ≤ sgn0 * γ k := hσ k hk2 hkd
            have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            have h2 : 1 - (k : ℝ) ≤ 0 := by linarith
            have h3 : (0 : ℝ) ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
            exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
          have hdesc := descartes_at_most_one_pos_root hd2 G hG_deg hG_c0 hG_c1 hG_rest
          have hG_roots : G.roots = g.roots.map Neg.neg := by
            have hcne : sgn0 * (-1 : ℝ) ^ d ≠ 0 :=
              mul_ne_zero (hsgn0_val.elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num))
                (pow_ne_zero d (by norm_num))
            rw [show G = C (sgn0 * (-1 : ℝ) ^ d) * g.comp (-X) from rfl,
              roots_C_mul hcne, roots_comp_neg_X]
          rw [hG_roots, Multiset.filter_map, Multiset.card_map] at hdesc
          have hfilt_neg : (g.roots.filter (fun r => ¬ (0 ≤ r))).card ≤ 1 := by
            have hfeq : g.roots.filter (fun r => ¬ (0 ≤ r)) =
                g.roots.filter ((fun r => 0 < r) ∘ Neg.neg) :=
              Multiset.filter_congr fun r _ => by simp [not_le]
            rw [hfeq]; exact hdesc
          have hsum_c := multiset_card_filter_add_not g.roots (fun r => 0 ≤ r)
          omega
        · have hσ_eq : σ = sgn0 := by
            have h2 := hσ 2 le_rfl hd2
            norm_num at h2
            rcases hσ_val with rfl | rfl <;> rcases hsgn0_val with h | h <;> rw [h] at hsgn0_γ2 ⊢ <;>
              linarith
          subst hσ_eq
          right
          let G := C sgn0 * g
          have hG_deg : G.natDegree ≤ d := le_trans (Polynomial.natDegree_C_mul_le _ _) hg_deg.le
          have hG_c0 : 0 < G.coeff d := by simp only [G, Polynomial.coeff_C_mul, hg_top]; exact hsgn0_pos
          have hG_c1 : G.coeff (d - 1) = 0 := by
            simp only [G, Polynomial.coeff_C_mul, ((polyZeroSum_iff hd).mp hg_zs).2, mul_zero]
          have hG_rest : ∀ k, 2 ≤ k → k ≤ d → G.coeff (d - k) ≤ 0 := fun k hk2 hkd => by
            simp only [G, Polynomial.coeff_C_mul]
            dsimp only [g]
            rw [diagOp_coeff, ite_eq_left (Nat.sub_le d k), Nat.sub_sub_self hkd, ite_eq_right (by omega),
              g0Minus_coeff (by omega) (le_trans hkd hnd)]
            have hrew : sgn0 * (γ k * ((-1 : ℝ) ^ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ))) =
                (sgn0 * ((-1 : ℝ) ^ k * γ k)) * (1 - (k : ℝ)) * (Nat.choose n k : ℝ) := by ring
            rw [hrew]
            have h1 : 0 ≤ sgn0 * ((-1 : ℝ) ^ k * γ k) := hσ k hk2 hkd
            have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            have h2 : 1 - (k : ℝ) ≤ 0 := by linarith
            have h3 : (0 : ℝ) ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
            exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
          have hdesc := descartes_at_most_one_pos_root hd2 G hG_deg hG_c0 hG_c1 hG_rest
          have hG_roots : G.roots = g.roots :=
            roots_C_mul (hsgn0_val.elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)) g
          rw [hG_roots] at hdesc
          have hfilt_pos : (g.roots.filter (fun r => ¬ (r ≤ 0))).card ≤ 1 := by
            have hfeq : g.roots.filter (fun r => ¬ (r ≤ 0)) = g.roots.filter (fun r => 0 < r) :=
              Multiset.filter_congr fun r _ => by simp [not_le]
            rw [hfeq]; exact hdesc
          have hsum_c := multiset_card_filter_add_not g.roots (fun r => r ≤ 0)
          omega
    · rintro ⟨_, hg_R, hg_side⟩
      by_cases hd2_eq : d = 2
      · subst hd2_eq
        intro h hh hhR
        refine ⟨diagOp_mem_polyZeroSum (by omega) γ h, ?_⟩
        have hdiag2 : diagOp n 2 γ h = C (γ 0 * h.coeff n) * X ^ 2 + C (γ 2 * h.coeff (n - 2)) := by
          ext k
          rw [diagOp_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
          rcases k with _ | _ | _ | k
          · simp
          · simp
          · simp
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
        have hg2_eq : g = C (γ 0) * X ^ 2 + C (-(Nat.choose n 2 : ℝ) * γ 2) := by
          ext k
          dsimp only [g]
          rw [diagOp_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
          rcases k with _ | _ | _ | k
          · simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, show (2 : ℕ) ≠ 1 by decide,
              show (0 : ℕ) ≠ 2 by decide, zero_add]
            rw [g0Minus_coeff (by omega) hnd]; norm_num; ring
          · simp
          · simp only [le_rfl, ↓reduceIte, Nat.sub_self, show (0 : ℕ) ≠ 1 by decide,
              Nat.sub_zero, show (2 : ℕ) ≠ 0 by decide, add_zero]
            have htop_m : (g0Minus n).coeff n = 1 := by simpa using g0Minus_coeff (by omega) (Nat.zero_le n)
            rw [htop_m, mul_one]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
        have hγ02_nn : 0 ≤ γ 0 * γ 2 := by
          by_contra hneg
          have hlt : γ 0 * γ 2 < 0 := not_le.mp hneg
          have hch_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnd)
          have hγ2_ne : γ 2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hlt; exact lt_irrefl 0 hlt
          have hc_pos : 0 < γ 0 * (-(Nat.choose n 2 : ℝ) * γ 2) := by nlinarith
          rw [hg2_eq] at hg_R
          exact not_isRealRooted_C_mul_X_pow_add_C le_rfl hγ0
            (mul_ne_zero (neg_ne_zero.mpr hch_pos.ne') hγ2_ne) (fun _ => hc_pos) hg_R
        have hh_sign : h.coeff n * h.coeff (n - 2) ≤ 0 := by
          have hht_R : IsRealRooted (derivative^[n - 2] h) := by
            have hiter : ∀ s : ℕ, IsRealRooted (derivative^[s] h) := by
              intro s; induction s with
              | zero => exact hhR
              | succ s ih => rw [Function.iterate_succ_apply']; exact isRealRooted_derivative ih
            exact hiter (n - 2)
          let ht := C ((Nat.factorial 2 : ℝ) / (Nat.factorial n : ℝ)) * (derivative^[n - 2] h)
          have hht_norm := normCoeff_iter_deriv (n := n) (d := 2) (by omega) hnd h
          have hht_c2 : ht.coeff 2 = h.coeff n := by
            have h0 := hht_norm 0 (Nat.zero_le 2); unfold normCoeff at h0
            simpa [ht] using h0
          have hht_c1 : ht.coeff 1 = 0 := by
            have h1 := hht_norm 1 (by omega); unfold normCoeff at h1
            have hc1 : h.coeff (n - 1) = 0 := ((polyZeroSum_iff (by omega)).mp hh).2
            rw [hc1, zero_div] at h1
            have hch : (Nat.choose 2 1 : ℝ) ≠ 0 := by norm_num
            exact (div_eq_zero_iff.mp h1).resolve_right hch
          have hht_c0 : ht.coeff 0 = h.coeff (n - 2) / (Nat.choose n 2 : ℝ) := by
            have h2 := hht_norm 2 le_rfl; unfold normCoeff at h2
            simpa [ht] using h2
          have hht_deg : ht.natDegree ≤ 2 := by
            have hiter_deg : ∀ (s : ℕ) (p : Polynomial ℝ), (derivative^[s] p).natDegree ≤ p.natDegree - s := by
              intro s
              induction s with
              | zero => intro p; simp
              | succ s ih =>
                intro p; rw [Function.iterate_succ_apply']
                exact le_trans (Polynomial.natDegree_derivative_le _)
                  (le_trans (Nat.sub_le_sub_right (ih p) 1) (by omega))
            have hh_deg : h.natDegree ≤ n := ((polyZeroSum_iff (by omega)).mp hh).1
            exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (hiter_deg (n - 2) h) (by omega))
          have hht_eq : ht = C (h.coeff n) * X ^ 2 + C (h.coeff (n - 2) / (Nat.choose n 2 : ℝ)) := by
            ext k; rcases k with _ | _ | _ | k
            · simp [hht_c0]
            · simp [hht_c1]
            · simp [hht_c2]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hht_deg (by omega))]
              simp
          have hht_R2 : IsRealRooted ht := isRealRooted_mul (isRealRooted_C _) hht_R
          rw [hht_eq] at hht_R2
          by_contra hpos
          have hgt : 0 < h.coeff n * h.coeff (n - 2) := not_le.mp hpos
          have hch_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnd)
          have ha_ne : h.coeff n ≠ 0 := left_ne_zero_of_mul hgt.ne'
          have hb_ne : h.coeff (n - 2) ≠ 0 := right_ne_zero_of_mul hgt.ne'
          exact not_isRealRooted_C_mul_X_pow_add_C le_rfl ha_ne (div_ne_zero hb_ne hch_pos.ne')
            (fun _ => by rw [← mul_div_assoc]; exact div_pos hgt hch_pos) hht_R2
        rw [hdiag2]
        by_cases ha0 : γ 0 * h.coeff n = 0
        · rw [ha0, map_zero, zero_mul, zero_add]; exact isRealRooted_C _
        · have hprod_le : (γ 0 * h.coeff n) * (γ 2 * h.coeff (n - 2)) ≤ 0 := by
            have : (γ 0 * h.coeff n) * (γ 2 * h.coeff (n - 2)) =
                (γ 0 * γ 2) * (h.coeff n * h.coeff (n - 2)) := by ring
            rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hγ02_nn hh_sign
          have hdiv_nn : 0 ≤ -(γ 2 * h.coeff (n - 2)) / (γ 0 * h.coeff n) := by
            have : -(γ 2 * h.coeff (n - 2)) / (γ 0 * h.coeff n) =
                -((γ 0 * h.coeff n) * (γ 2 * h.coeff (n - 2))) / (γ 0 * h.coeff n) ^ 2 := by
              field_simp [left_ne_zero_of_mul ha0, right_ne_zero_of_mul ha0]
            rw [this]; exact div_nonneg (by linarith) (sq_nonneg _)
          set s := Real.sqrt (-(γ 2 * h.coeff (n - 2)) / (γ 0 * h.coeff n))
          have hfac : C (γ 0 * h.coeff n) * X ^ 2 + C (γ 2 * h.coeff (n - 2)) =
              C (γ 0 * h.coeff n) * ((X - C s) * (X + C s)) := by
            have hsq : s ^ 2 = -(γ 2 * h.coeff (n - 2)) / (γ 0 * h.coeff n) := Real.sq_sqrt hdiv_nn
            have hmul : (γ 0 * h.coeff n) * s ^ 2 = -(γ 2 * h.coeff (n - 2)) := by
              rw [hsq]; field_simp [left_ne_zero_of_mul ha0, right_ne_zero_of_mul ha0]
            have hC : C (γ 0 * h.coeff n) * C (s ^ 2) = -C (γ 2 * h.coeff (n - 2)) := by
              rw [← map_mul, hmul, map_neg]
            calc C (γ 0 * h.coeff n) * X ^ 2 + C (γ 2 * h.coeff (n - 2))
                = C (γ 0 * h.coeff n) * X ^ 2 - C (γ 0 * h.coeff n) * C (s ^ 2) := by rw [hC]; ring
              _ = C (γ 0 * h.coeff n) * ((X - C s) * (X + C s)) := by rw [map_pow]; ring
          rw [hfac]
          exact isRealRooted_mul (isRealRooted_C _)
            (isRealRooted_mul (isRealRooted_X_sub_C s) (isRealRooted_X_add_C s))
      have hd3 : 3 ≤ d := by omega
      intro h hh hhR
      refine ⟨diagOp_mem_polyZeroSum hd γ h, ?_⟩
      rcases hg_side with hge_pos | hge_neg
      · let g₁ : Polynomial ℝ := C (γ 0)⁻¹ * g
        have hg₁_zs : g₁ ∈ polyZeroSum d := by
          rw [polyZeroSum_iff hd]
          refine ⟨le_trans (Polynomial.natDegree_C_mul_le _ _) hg_deg.le, ?_⟩
          rw [Polynomial.coeff_C_mul, ((polyZeroSum_iff hd).mp hg_zs).2, mul_zero]
        have hg₁_top : g₁.coeff d = 1 := by
          rw [Polynomial.coeff_C_mul, hg_top, inv_mul_cancel₀ hγ0]
        have hg₁_deg : g₁.natDegree = d :=
          le_antisymm (le_trans (Polynomial.natDegree_C_mul_le _ _) hg_deg.le)
            (Polynomial.le_natDegree_of_ne_zero (by rw [hg₁_top]; exact one_ne_zero))
        have hg₁_monic : g₁.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hg₁_deg, hg₁_top]
        have hg₁_R : IsRealRooted g₁ := isRealRooted_mul (isRealRooted_C _) hg_R
        have hg₁_roots : g₁.roots = g.roots := roots_C_mul (inv_ne_zero hγ0) g
        have hg₁_inH : InHPlus d g₁ :=
          inHPlus_of_monic_nonneg_roots hd2 hg₁_zs hg₁_monic hg₁_deg hg₁_R (hg₁_roots ▸ hge_pos)
        have hdiag_eq : diagOp n d γ h = C ((-1 : ℝ) ^ n * γ 0) * TgOp n d g₁ (h.comp (-X)) := by
          ext m
          rw [diagOp_coeff, Polynomial.coeff_C_mul, TgOp_coeff]
          split_ifs with hmd h1
          · ring
          · set k := d - m
            have hkd : k ≤ d := Nat.sub_le d m
            have hch_d : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
            have hch_n : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (le_trans hkd hnd)).ne'
            have hden : 1 - (k : ℝ) ≠ 0 := by
              intro h0
              have : (k : ℝ) = (1 : ℕ) := by push_cast; linarith
              exact h1 (Nat.cast_injective this)
            have hg₁_c : g₁.coeff (d - k) = (γ 0)⁻¹ * γ k * (-1 : ℝ) ^ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ) := by
              simp only [g₁, g, Polynomial.coeff_C_mul, diagOp_coeff, ite_eq_left (Nat.sub_le d k),
                Nat.sub_sub_self hkd, ite_eq_right h1, g0Minus_coeff (by omega) (le_trans hkd hnd)]
              ring
            unfold normCoeff
            rw [hg₁_c, coeff_comp_neg_X]
            have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) = 1 := by
              rw [← pow_add, ← pow_add, show n + k + (n - k) = 2 * n by omega, pow_mul]; norm_num
            field_simp [hch_d, hch_n, hden, hγ0]
            linear_combination γ k * h.coeff (n - k) * hpow.symm
          · ring
        have hhneg_zs : h.comp (-X) ∈ polyZeroSum n := by
          rw [polyZeroSum_iff (by omega)]
          refine ⟨le_trans Polynomial.natDegree_comp_le (by simp [((polyZeroSum_iff (by omega)).mp hh).1]), ?_⟩
          rw [coeff_comp_neg_X, ((polyZeroSum_iff (by omega)).mp hh).2, mul_zero]
        have hhneg_R : IsRealRooted (h.comp (-X)) := by
          have : (-X : Polynomial ℝ) = C (-1) * X + C 0 := by simp
          rw [this]; exact (isRealRooted_comp_linear (by norm_num : (-1 : ℝ) ≠ 0)).mpr hhR
        obtain ⟨ht_zs, ht_R, ht_eq⟩ := proof_lem_2_1_rolle hd hnd g₁ hg₁_zs hg₁_top (h.comp (-X)) hhneg_zs hhneg_R
        rw [hdiag_eq, ht_eq]
        exact isRealRooted_mul (isRealRooted_C _) ((preserver_of_inHPlus hd3 g₁ hg₁_inH _ ht_zs ht_R).2)
      · let g₁ : Polynomial ℝ := C ((-1 : ℝ) ^ d * (γ 0)⁻¹) * g.comp (-X)
        have hc_ne : (-1 : ℝ) ^ d * (γ 0)⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero d (by norm_num)) (inv_ne_zero hγ0)
        have hg₁_zs : g₁ ∈ polyZeroSum d := by
          rw [polyZeroSum_iff hd]
          refine ⟨le_trans (Polynomial.natDegree_C_mul_le _ _)
            (le_trans Polynomial.natDegree_comp_le (by simp [hg_deg])), ?_⟩
          rw [Polynomial.coeff_C_mul, coeff_comp_neg_X, ((polyZeroSum_iff hd).mp hg_zs).2, mul_zero, mul_zero]
        have hg₁_top : g₁.coeff d = 1 := by
          rw [Polynomial.coeff_C_mul, coeff_comp_neg_X, hg_top]
          have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
          calc (-1 : ℝ) ^ d * (γ 0)⁻¹ * ((-1 : ℝ) ^ d * γ 0)
              = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * ((γ 0)⁻¹ * γ 0) := by ring
            _ = 1 := by rw [hsq, inv_mul_cancel₀ hγ0, mul_one]
        have hg₁_deg : g₁.natDegree = d :=
          le_antisymm ((polyZeroSum_iff hd).mp hg₁_zs).1
            (Polynomial.le_natDegree_of_ne_zero (by rw [hg₁_top]; exact one_ne_zero))
        have hg₁_monic : g₁.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hg₁_deg, hg₁_top]
        have hg₁_R : IsRealRooted g₁ := by
          refine isRealRooted_mul (isRealRooted_C _) ?_
          have : (-X : Polynomial ℝ) = C (-1) * X + C 0 := by simp
          rw [this]; exact (isRealRooted_comp_linear (by norm_num : (-1 : ℝ) ≠ 0)).mpr hg_R
        have hg₁_ge : d - 1 ≤ (g₁.roots.filter (fun r => 0 ≤ r)).card := by
          rw [show g₁ = C ((-1 : ℝ) ^ d * (γ 0)⁻¹) * g.comp (-X) from rfl,
            roots_C_mul hc_ne, roots_comp_neg_X, Multiset.filter_map, Multiset.card_map]
          have hfeq : g.roots.filter ((fun r => 0 ≤ r) ∘ Neg.neg) = g.roots.filter (fun r => r ≤ 0) :=
            Multiset.filter_congr fun r _ => by simp
          rw [hfeq]; exact hge_neg
        have hg₁_inH : InHPlus d g₁ :=
          inHPlus_of_monic_nonneg_roots hd2 hg₁_zs hg₁_monic hg₁_deg hg₁_R hg₁_ge
        have hdiag_eq : diagOp n d γ h = C (γ 0) * TgOp n d g₁ h := by
          ext m
          rw [diagOp_coeff, Polynomial.coeff_C_mul, TgOp_coeff]
          split_ifs with hmd h1
          · ring
          · set k := d - m
            have hkd : k ≤ d := Nat.sub_le d m
            have hch_d : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
            have hch_n : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (le_trans hkd hnd)).ne'
            have hden : 1 - (k : ℝ) ≠ 0 := by
              intro h0
              have : (k : ℝ) = (1 : ℕ) := by push_cast; linarith
              exact h1 (Nat.cast_injective this)
            have hg₁_c : g₁.coeff (d - k) = (γ 0)⁻¹ * γ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ) := by
              simp only [g₁, g, Polynomial.coeff_C_mul, coeff_comp_neg_X, diagOp_coeff,
                ite_eq_left (Nat.sub_le d k), Nat.sub_sub_self hkd, ite_eq_right h1,
                g0Minus_coeff (by omega) (le_trans hkd hnd)]
              have hpow : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ k = 1 := by
                rw [← pow_add, ← pow_add, show d + (d - k) + k = 2 * d by omega, pow_mul]; norm_num
              calc (-1 : ℝ) ^ d * (γ 0)⁻¹ * ((-1 : ℝ) ^ (d - k) *
                    (γ k * ((-1 : ℝ) ^ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ))))
                  = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ k) *
                      ((γ 0)⁻¹ * γ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ)) := by ring
                _ = (γ 0)⁻¹ * γ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ) := by rw [hpow, one_mul]
            unfold normCoeff
            rw [hg₁_c]
            field_simp [hch_d, hch_n, hden, hγ0]
          · ring
        obtain ⟨ht_zs, ht_R, ht_eq⟩ := proof_lem_2_1_rolle hd hnd g₁ hg₁_zs hg₁_top h hh hhR
        rw [hdiag_eq, ht_eq]
        exact isRealRooted_mul (isRealRooted_C _) ((preserver_of_inHPlus hd3 g₁ hg₁_inH _ ht_zs ht_R).2)
  have hpart2 : ∀ p : MvPolynomial (Fin n) ℝ, IsHookShaped n d p →
      MvPolynomial.eval (fun _ => 1) p ≠ 0 →
      (IsHyperbolic p (fun _ => 1) ↔
        HasOneSideAtLeastSubOne d
          (slicePoly p (fun i => (if i.val = 0 then (1 : ℝ) else 0) - (n : ℝ)⁻¹)
            (fun _ => 1))) := by
    rintro p ⟨a, rfl⟩ hp1
    let γ : ℕ → ℝ := fun j =>
      (∑ i ∈ Finset.Icc (max 1 j) d, a i * (Nat.choose i j : ℝ)) / (Nat.choose n j : ℝ)
    have hγ0_eq : γ 0 = MvPolynomial.eval (fun _ => 1) (hookPoly n d a) := by
      dsimp only [γ, hookPoly]
      rw [min_eq_right hnd, map_sum]
      simp only [max_eq_left (Nat.zero_le 1), Nat.choose_zero_right, Nat.cast_one, mul_one, div_one]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := (Finset.mem_Icc.mp hi).2
      rw [map_mul, map_mul, MvPolynomial.eval_C, map_pow, eTilde_eval_one (by omega),
        eTilde_eval_one (le_trans hid hnd), one_pow, mul_one, mul_one]
    have hγ0 : γ 0 ≠ 0 := hγ0_eq.symm ▸ hp1
    have hslice_diag : ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
        C ((-1 : ℝ) ^ d) * slicePoly (hookPoly n d a) x (fun _ => -1) = diagOp n d γ (rootPoly x) := by
      intro x hx_sum
      rw [hookPoly_slice_eq_sum hd hnd a x hx_sum]
      unfold diagOp
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj1 : j = 1
      · simp [hj1]
      · rw [ite_eq_right hj1, ite_eq_right hj1]
        congr 2
        dsimp only [γ, normCoeff]
        ring
    let u : Fin n → ℝ := fun i => (if i.val = 0 then (1 : ℝ) else 0) - (n : ℝ)⁻¹
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hu_sum : ∑ i : Fin n, u i = 0 := by
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have h1 : ∑ i : Fin n, (if i.val = 0 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
        · simp
        · intro i _ hi; rw [ite_eq_right (fun h => hi (Fin.ext h))]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, mul_inv_cancel₀ hn0, sub_self]
    have hroot_u : rootPoly u = C ((n : ℝ)⁻¹ ^ n) * (g0Plus n).comp (C (n : ℝ) * X) := by
      unfold rootPoly g0Plus
      rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
      have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ h0_mem]
      have hfac0 : X - C (u ⟨0, by omega⟩) = C (n : ℝ)⁻¹ * (C (n : ℝ) * X - C ((n : ℝ) - 1)) := by
        simp only [u, ↓reduceIte, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn0, map_one, one_mul]
        congr 1; congr 1; field_simp [hn0]
      have hrest : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), (X - C (u i)) =
          (C (n : ℝ)⁻¹ * (C (n : ℝ) * X + 1)) ^ (n - 1) := by
        have hterm : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
            X - C (u i) = C (n : ℝ)⁻¹ * (C (n : ℝ) * X + 1) := by
          intro i hi
          have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp only [u, ite_eq_right hne, zero_sub, map_neg, sub_neg_eq_add, mul_add, ← mul_assoc,
            ← map_mul, inv_mul_cancel₀ hn0, map_one, one_mul, mul_one]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem h0_mem,
          Finset.card_univ, Fintype.card_fin]
      rw [hfac0, hrest, mul_pow, ← map_pow]
      have hpow : (n : ℝ)⁻¹ ^ n = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ ^ (n - 1) := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      rw [hpow, map_mul]; ring
    have hslice_u : slicePoly (hookPoly n d a) u (fun _ => 1) =
        C ((n : ℝ)⁻¹ ^ d) * (diagOp n d γ (g0Minus n)).comp (C (n : ℝ) * X) := by
      have h1 : slicePoly (hookPoly n d a) u (fun _ => 1) =
          C ((-1 : ℝ) ^ d) * (diagOp n d γ (rootPoly u)).comp (-X) := by
        have hs := hslice_diag u hu_sum
        have hneg : slicePoly (hookPoly n d a) u (fun _ => 1) =
            (slicePoly (hookPoly n d a) u (fun _ => -1)).comp (-X) := by
          refine Polynomial.funext fun t => ?_
          rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, slicePoly_eval, slicePoly_eval]
          exact congrArg (fun v => MvPolynomial.eval v (hookPoly n d a)) (funext fun i => by ring)
        have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
        rw [hneg, ← hs, Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc, ← map_mul, hsq, map_one, one_mul]
      rw [h1]
      ext m
      rw [Polynomial.coeff_C_mul, coeff_comp_neg_X, diagOp_coeff, Polynomial.coeff_C_mul,
        coeff_comp_C_mul_X, diagOp_coeff]
      split_ifs with hmd h1
      · ring
      · set k := d - m
        have hkd : k ≤ d := Nat.sub_le d m
        have hru : (rootPoly u).coeff (n - k) = (n : ℝ)⁻¹ ^ k * (g0Plus n).coeff (n - k) := by
          rw [hroot_u, Polynomial.coeff_C_mul, coeff_comp_C_mul_X]
          have hpow : (n : ℝ)⁻¹ ^ n * (n : ℝ) ^ (n - k) = (n : ℝ)⁻¹ ^ k := by
            rw [inv_pow, inv_pow, show (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) by
              rw [← pow_add, Nat.add_sub_cancel' (le_trans hkd hnd)]]
            field_simp [pow_ne_zero k hn0, pow_ne_zero (n - k) hn0]
          calc (n : ℝ)⁻¹ ^ n * ((g0Plus n).coeff (n - k) * (n : ℝ) ^ (n - k))
              = ((n : ℝ)⁻¹ ^ n * (n : ℝ) ^ (n - k)) * (g0Plus n).coeff (n - k) := by ring
            _ = (n : ℝ)⁻¹ ^ k * (g0Plus n).coeff (n - k) := by rw [hpow]
        rw [hru, g0Plus_coeff (by omega) (le_trans hkd hnd), g0Minus_coeff (by omega) (le_trans hkd hnd)]
        have hsign : (-1 : ℝ) ^ d * (-1 : ℝ) ^ m = (-1 : ℝ) ^ k := by
          rw [← pow_add, show d + m = k + 2 * m by omega, pow_add, pow_mul]; norm_num
        have hpow_n : (n : ℝ)⁻¹ ^ d * (n : ℝ) ^ m = (n : ℝ)⁻¹ ^ k := by
          rw [inv_pow, inv_pow, show (n : ℝ) ^ d = (n : ℝ) ^ k * (n : ℝ) ^ m by
            rw [← pow_add, Nat.sub_add_cancel hmd]]
          field_simp [pow_ne_zero k hn0, pow_ne_zero m hn0]
        calc (-1 : ℝ) ^ d * ((-1 : ℝ) ^ m * (γ k * ((n : ℝ)⁻¹ ^ k * ((1 - (k : ℝ)) * (Nat.choose n k : ℝ)))))
            = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ m) * (n : ℝ)⁻¹ ^ k * (γ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ)) := by ring
          _ = (-1 : ℝ) ^ k * ((n : ℝ)⁻¹ ^ d * (n : ℝ) ^ m) * (γ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ)) := by
              rw [hsign, hpow_n]
          _ = (n : ℝ)⁻¹ ^ d * (γ k * ((-1 : ℝ) ^ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ)) * (n : ℝ) ^ m) := by ring
      · ring
    have hside_iff : HasOneSideAtLeastSubOne d (slicePoly (hookPoly n d a) u (fun _ => 1)) ↔
        HasOneSideAtLeastSubOne d (diagOp n d γ (g0Minus n)) := by
      rw [hslice_u]
      set F := diagOp n d γ (g0Minus n)
      have hc_ne : (n : ℝ)⁻¹ ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero hn0)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdeg_eq : (C ((n : ℝ)⁻¹ ^ d) * F.comp (C (n : ℝ) * X)).natDegree = F.natDegree := by
        rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_comp,
          Polynomial.natDegree_C_mul hn0, Polynomial.natDegree_X, mul_one]
      have hR_iff : IsRealRooted (C ((n : ℝ)⁻¹ ^ d) * F.comp (C (n : ℝ) * X)) ↔ IsRealRooted F := by
        constructor
        · intro hR
          have h1 : IsRealRooted (F.comp (C (n : ℝ) * X)) := by
            have : F.comp (C (n : ℝ) * X) =
                C (((n : ℝ)⁻¹ ^ d)⁻¹) * (C ((n : ℝ)⁻¹ ^ d) * F.comp (C (n : ℝ) * X)) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
            rw [this]; exact isRealRooted_mul (isRealRooted_C _) hR
          rw [show C (n : ℝ) * X = C (n : ℝ) * X + C 0 by simp] at h1
          exact (isRealRooted_comp_linear hn0).mp h1
        · intro hR
          refine isRealRooted_mul (isRealRooted_C _) ?_
          rw [show C (n : ℝ) * X = C (n : ℝ) * X + C 0 by simp]
          exact (isRealRooted_comp_linear hn0).mpr hR
      have hroots_eq : (C ((n : ℝ)⁻¹ ^ d) * F.comp (C (n : ℝ) * X)).roots = F.roots.map (fun r => r / (n : ℝ)) := by
        rw [roots_C_mul hc_ne, roots_comp_C_mul_X hn0]
      have hpos_card : ((C ((n : ℝ)⁻¹ ^ d) * F.comp (C (n : ℝ) * X)).roots.filter (fun r => 0 ≤ r)).card =
          (F.roots.filter (fun r => 0 ≤ r)).card := by
        rw [hroots_eq, Multiset.filter_map, Multiset.card_map]
        congr 1
        refine Multiset.filter_congr fun r _ => ?_
        exact div_nonneg_iff.trans ⟨fun h => h.elim And.left (fun ⟨_, h2⟩ => by linarith),
          fun h => Or.inl ⟨h, hn_pos.le⟩⟩
      have hneg_card : ((C ((n : ℝ)⁻¹ ^ d) * F.comp (C (n : ℝ) * X)).roots.filter (fun r => r ≤ 0)).card =
          (F.roots.filter (fun r => r ≤ 0)).card := by
        rw [hroots_eq, Multiset.filter_map, Multiset.card_map]
        congr 1
        refine Multiset.filter_congr fun r _ => ?_
        exact div_nonpos_iff.trans ⟨fun h => h.elim (fun ⟨_, h2⟩ => by linarith) And.left,
          fun h => Or.inr ⟨h, hn_pos.le⟩⟩
      unfold HasOneSideAtLeastSubOne
      rw [hdeg_eq, hR_iff, hpos_card, hneg_card]
    rw [hside_iff, ← hpart1 γ hγ0]
    constructor
    · rintro ⟨_, hall⟩
      intro f hf_zs hf_R
      refine ⟨diagOp_mem_polyZeroSum hd γ f, ?_⟩
      by_cases hn1 : n = 1
      · have hd1 : d = 1 := by omega
        subst hd1
        exact isRealRooted_of_natDegree_le_one (diagOp_natDegree_le n 1 γ f)
      have hn2 : 2 ≤ n := by omega
      refine approx_polyZeroSum_by_full_deg hn2 hf_zs hf_R (diagOp n d γ)
        (fun c q => by
          ext k
          rw [Polynomial.coeff_C_mul, diagOp_coeff, diagOp_coeff]
          split_ifs <;> simp [Polynomial.coeff_C_mul, mul_left_comm])
        (fun q => diagOp_natDegree_le n d γ q)
        (fun P L hP k _ => by
          simp_rw [diagOp_coeff]
          split_ifs with hkd
          · exact tendsto_const_nhds
          · exact tendsto_const_nhds.mul (hP (n - (d - k)) (by omega)))
        (fun x hx_sum => ?_)
      rw [← hslice_diag x hx_sum]
      have hneg : slicePoly (hookPoly n d a) x (fun _ => -1) =
          (slicePoly (hookPoly n d a) x (fun _ => 1)).comp (-X) := by
        refine Polynomial.funext fun t => ?_
        rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, slicePoly_eval, slicePoly_eval]
        exact congrArg (fun v => MvPolynomial.eval v (hookPoly n d a)) (funext fun i => by ring)
      rw [hneg]
      refine isRealRooted_mul (isRealRooted_C _) ?_
      rw [show (-X : Polynomial ℝ) = C (-1) * X + C 0 by simp]
      exact (isRealRooted_comp_linear (by norm_num : (-1 : ℝ) ≠ 0)).mpr (hall x)
    · intro hpres
      refine ⟨hp1, fun y => ?_⟩
      set s : ℝ := (∑ i : Fin n, y i) / (n : ℝ)
      let x : Fin n → ℝ := fun i => y i - s
      have hx_sum : ∑ i : Fin n, x i = 0 := by
        simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, s]
        field_simp [hn0]; ring
      have hrel : slicePoly (hookPoly n d a) y (fun _ => 1) =
          C ((-1 : ℝ) ^ d) * (diagOp n d γ (rootPoly x)).comp (C (-1) * X + C (-s)) := by
        refine Polynomial.funext fun t => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C,
          ← hslice_diag x hx_sum, Polynomial.eval_mul, Polynomial.eval_C, slicePoly_eval, slicePoly_eval]
        have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
        rw [← mul_assoc, hsq, one_mul]
        have harg : (fun j => y j + (1 : ℝ) * t) = (fun j => x j + (-1 : ℝ) * (-1 * t + -s)) := by
          ext j; dsimp only [x]; ring
        simpa only [one_mul] using congrArg (fun v => MvPolynomial.eval v (hookPoly n d a)) harg
      rw [hrel]
      exact isRealRooted_mul (isRealRooted_C _)
        ((isRealRooted_comp_linear (by norm_num : (-1 : ℝ) ≠ 0)).mpr
          ((hpres (rootPoly x) (rootPoly_mem_polyZeroSum (by omega) x hx_sum)
            (isRealRooted_prod Finset.univ _ (fun _ _ => isRealRooted_X_sub_C _))).2))
  have hpart3 : ∀ γ : ℕ → ℝ, γ 0 = 0 →
      (IsZeroSumPreserver n d (diagOp n d γ) ↔
        HasAllFiniteRootsOneSide (diagOp n d γ (g0Minus n))) := by
    intro γ hγ0
    set g := diagOp n d γ (g0Minus n)
    by_cases hd1 : d = 1
    · subst hd1
      have hdiag0 : ∀ f, diagOp n 1 γ f = 0 := fun f => by
        ext m; rw [diagOp_coeff]; split_ifs with h1 h2
        · rfl
        · have : 1 - m = 0 := by omega
          rw [this, hγ0, zero_mul]; rfl
        · rfl
      constructor
      · intro _
        rw [show g = 0 from hdiag0 _]
        exact ⟨isRealRooted_zero, Or.inl (fun r hr => by simp at hr)⟩
      · intro _ f _ _
        rw [hdiag0 f]
        exact ⟨zero_mem _, isRealRooted_zero⟩
    have hd2 : 2 ≤ d := by omega
    constructor
    · intro hpres
      have hg_R : IsRealRooted g :=
        (hpres (g0Minus n) (g0Minus_mem_polyZeroSum (by omega)) (g0Minus_isRealRooted n)).2
      refine ⟨hg_R, ?_⟩
      by_cases hg0 : g = 0
      · left; intro r hr; rw [hg0] at hr; simp at hr
      rcases polya_schur_diag_signs hd2 hnd γ hpres with ⟨σ, hσ_val, hσ⟩ | ⟨σ, hσ_val, hσ⟩
      · left
        have hσ_ne : σ ≠ 0 := hσ_val.elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
        have hneg_ne : g.comp (-X) ≠ 0 := by
          intro h0
          have h1 := congrArg (fun p => p.comp (-X)) h0
          rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
            Polynomial.comp_X, Polynomial.zero_comp] at h1
          exact hg0 h1
        have hno := no_pos_roots_of_same_sign_coeffs hneg_ne (-(σ * (-1 : ℝ) ^ d))
          (neg_ne_zero.mpr (mul_ne_zero hσ_ne (pow_ne_zero d (by norm_num)))) fun m => by
          rw [coeff_comp_neg_X]
          dsimp only [g]
          rw [diagOp_coeff]
          by_cases hmd : m ≤ d
          · rw [ite_eq_left hmd]
            by_cases h1 : d - m = 1
            · simp [h1]
            · by_cases h0 : d - m = 0
              · rw [ite_eq_right h1, h0, hγ0, zero_mul, mul_zero, mul_zero]
              · rw [ite_eq_right h1, g0Minus_coeff (by omega) (le_trans (Nat.sub_le d m) hnd)]
                set k := d - m
                have hk2 : 2 ≤ k := by omega
                have hpow : (-1 : ℝ) ^ d * (-1 : ℝ) ^ m * (-1 : ℝ) ^ k = 1 := by
                  rw [← pow_add, ← pow_add, show d + m + k = 2 * d by omega, pow_mul]; norm_num
                have hrew : -(σ * (-1 : ℝ) ^ d) * ((-1 : ℝ) ^ m *
                    (γ k * ((-1 : ℝ) ^ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ)))) =
                    ((-1 : ℝ) ^ d * (-1 : ℝ) ^ m * (-1 : ℝ) ^ k) *
                      (σ * γ k) * ((k : ℝ) - 1) * (Nat.choose n k : ℝ) := by ring
                rw [hrew, hpow, one_mul]
                have h1' : 0 ≤ σ * γ k := hσ k hk2 (Nat.sub_le d m)
                have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                have h2' : 0 ≤ (k : ℝ) - 1 := by linarith
                exact mul_nonneg (mul_nonneg h1' h2') (Nat.cast_nonneg _)
          · simp [hmd]
        intro r hr
        have hmem : -r ∈ (g.comp (-X)).roots := by
          rw [roots_comp_neg_X]; exact Multiset.mem_map.mpr ⟨r, hr, rfl⟩
        linarith [hno (-r) hmem]
      · right
        have hσ_ne : σ ≠ 0 := hσ_val.elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
        exact no_pos_roots_of_same_sign_coeffs hg0 (-σ) (neg_ne_zero.mpr hσ_ne) fun m => by
          dsimp only [g]
          rw [diagOp_coeff]
          by_cases hmd : m ≤ d
          · rw [ite_eq_left hmd]
            by_cases h1 : d - m = 1
            · simp [h1]
            · by_cases h0 : d - m = 0
              · rw [ite_eq_right h1, h0, hγ0, zero_mul, mul_zero]
              · rw [ite_eq_right h1, g0Minus_coeff (by omega) (le_trans (Nat.sub_le d m) hnd)]
                set k := d - m
                have hk2 : 2 ≤ k := by omega
                have hrew : -σ * (γ k * ((-1 : ℝ) ^ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ))) =
                    (σ * ((-1 : ℝ) ^ k * γ k)) * ((k : ℝ) - 1) * (Nat.choose n k : ℝ) := by ring
                rw [hrew]
                have h1' : 0 ≤ σ * ((-1 : ℝ) ^ k * γ k) := hσ k hk2 (Nat.sub_le d m)
                have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                have h2' : 0 ≤ (k : ℝ) - 1 := by linarith
                exact mul_nonneg (mul_nonneg h1' h2') (Nat.cast_nonneg _)
          · simp [hmd]
    · rintro ⟨hg_R, hg_side⟩ h hh hhR
      refine ⟨diagOp_mem_polyZeroSum hd γ h, ?_⟩
      let q : Polynomial ℝ := diagOp n d γ (g0Plus n)
      have hq_eq : q = C ((-1 : ℝ) ^ d) * g.comp (-X) := by
        ext m
        dsimp only [q, g]
        rw [diagOp_coeff, Polynomial.coeff_C_mul, coeff_comp_neg_X, diagOp_coeff]
        split_ifs with hmd h1
        · ring
        · set k := d - m
          rw [g0Plus_coeff (by omega) (le_trans (Nat.sub_le d m) hnd),
            g0Minus_coeff (by omega) (le_trans (Nat.sub_le d m) hnd)]
          have hpow : (-1 : ℝ) ^ d * (-1 : ℝ) ^ m * (-1 : ℝ) ^ k = 1 := by
            rw [← pow_add, ← pow_add, show d + m + k = 2 * d by omega, pow_mul]; norm_num
          calc γ k * ((1 - (k : ℝ)) * (Nat.choose n k : ℝ))
              = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ m * (-1 : ℝ) ^ k) *
                  (γ k * ((1 - (k : ℝ)) * (Nat.choose n k : ℝ))) := by rw [hpow, one_mul]
            _ = (-1 : ℝ) ^ d * ((-1 : ℝ) ^ m *
                  (γ k * ((-1 : ℝ) ^ k * (1 - (k : ℝ)) * (Nat.choose n k : ℝ)))) := by ring
        · ring
      have hq_deg : q.natDegree ≤ d - 2 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        dsimp only [q]; rw [diagOp_coeff]
        by_cases hmd : m ≤ d
        · rw [ite_eq_left hmd]
          by_cases h1 : d - m = 1
          · exact ite_eq_left h1
          · have h0 : d - m = 0 := by omega
            rw [ite_eq_right h1, h0, hγ0, zero_mul]
        · exact ite_eq_right hmd
      have hq_R : IsRealRooted q := by
        rw [hq_eq]
        refine isRealRooted_mul (isRealRooted_C _) ?_
        rw [show (-X : Polynomial ℝ) = C (-1) * X + C 0 by simp]
        exact (isRealRooted_comp_linear (by norm_num : (-1 : ℝ) ≠ 0)).mpr hg_R
      have hq_side : (∀ r ∈ q.roots, 0 ≤ r) ∨ (∀ r ∈ q.roots, r ≤ 0) := by
        have hqr : q.roots = g.roots.map Neg.neg := by
          rw [hq_eq, roots_C_mul (pow_ne_zero d (by norm_num)), roots_comp_neg_X]
        rcases hg_side with hpos | hneg
        · right; intro r hr
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp (hqr ▸ hr)
          linarith [hpos u hu]
        · left; intro r hr
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp (hqr ▸ hr)
          linarith [hneg u hu]
      let htilde : Polynomial ℝ := C ((Nat.factorial d : ℝ) / (Nat.factorial n : ℝ)) * (derivative^[n - d] h)
      have hht_deg : htilde.natDegree ≤ d := by
        have hiter_deg : ∀ (s : ℕ) (p : Polynomial ℝ), (derivative^[s] p).natDegree ≤ p.natDegree - s := by
          intro s; induction s with
          | zero => intro p; simp
          | succ s ih =>
            intro p; rw [Function.iterate_succ_apply']
            exact le_trans (Polynomial.natDegree_derivative_le _)
              (le_trans (Nat.sub_le_sub_right (ih p) 1) (by omega))
        exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (le_trans (hiter_deg (n - d) h) (by have := ((polyZeroSum_iff (by omega)).mp hh).1; omega))
      have hht_c1 : htilde.coeff (d - 1) = 0 := by
        have h1 := normCoeff_iter_deriv hd hnd h 1 hd
        unfold normCoeff at h1
        rw [((polyZeroSum_iff (by omega)).mp hh).2, zero_div] at h1
        exact (div_eq_zero_iff.mp h1).resolve_right (Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne')
      have hht_R : IsRealRooted htilde := by
        have hiter : ∀ s : ℕ, IsRealRooted (derivative^[s] h) := fun s => by
          induction s with
          | zero => exact hhR
          | succ s ih => rw [Function.iterate_succ_apply']; exact isRealRooted_derivative ih
        exact isRealRooted_mul (isRealRooted_C _) (hiter (n - d))
      have hDht_deg : (polarDeriv d htilde).natDegree ≤ d - 2 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        rw [polarDeriv_coeff]
        by_cases hmd : m = d
        · subst hmd; simp
        · by_cases hmd1 : m = d - 1
          · subst hmd1; rw [hht_c1, mul_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hht_deg (by omega)), mul_zero]
      have hDht_R : IsRealRooted (polarDeriv d htilde) := isRealRooted_polarDeriv hd hht_deg hht_R
      have hdiag_sz : diagOp n d γ h =
          C (-(1 / ((d : ℝ) * ((d : ℝ) - 1)))) * szegoComp (d - 2) q (polarDeriv d htilde) := by
        ext m
        rw [diagOp_coeff, Polynomial.coeff_C_mul]
        unfold szegoComp
        rw [Polynomial.finsetSum_coeff]
        by_cases hmd2 : m ≤ d - 2
        · set j : ℕ := d - 2 - m
          have hjm : d - 2 - j = m := by omega
          have hdm : d - m = j + 2 := by omega
          rw [ite_eq_left (by omega), ite_eq_right (by omega), Finset.sum_eq_single j]
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left hjm.symm]
            have hch_d2 : (Nat.choose (d - 2) j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            have hch_d : (Nat.choose d (j + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            have hch_n : (Nat.choose n (j + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
            have hd1' : (d : ℝ) - 1 ≠ 0 := by linarith
            have hq_c : q.coeff m = γ (j + 2) * (1 - ((j + 2 : ℕ) : ℝ)) * (Nat.choose n (j + 2) : ℝ) := by
              dsimp only [q]
              rw [diagOp_coeff, ite_eq_left (by omega), hdm, ite_eq_right (by omega),
                g0Plus_coeff (by omega) (by omega)]
              ring
            have hD_c : (polarDeriv d htilde).coeff m =
                ((j + 2 : ℕ) : ℝ) * (Nat.choose d (j + 2) : ℝ) * (h.coeff (n - (j + 2)) / (Nat.choose n (j + 2) : ℝ)) := by
              rw [polarDeriv_coeff]
              have hsub : (d : ℝ) - (m : ℝ) = ((j + 2 : ℕ) : ℝ) := by
                have : d = m + (j + 2) := by omega
                have : (d : ℝ) = (m : ℝ) + ((j + 2 : ℕ) : ℝ) := by exact_mod_cast this
                linarith
              rw [hsub]
              have hnc := normCoeff_iter_deriv hd hnd h (j + 2) (by omega)
              unfold normCoeff at hnc
              rw [show d - (j + 2) = m by omega] at hnc
              have hht_m : htilde.coeff m = (Nat.choose d (j + 2) : ℝ) * (h.coeff (n - (j + 2)) / (Nat.choose n (j + 2) : ℝ)) := by
                have htmp := (div_eq_iff hch_d).mp hnc
                dsimp only [htilde]
                linarith
              rw [hht_m]; ring
            have hch_id : ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * (Nat.choose d (j + 2) : ℝ) =
                (d : ℝ) * ((d : ℝ) - 1) * (Nat.choose (d - 2) j : ℝ) := by
              have hnat : (j + 1) * (j + 2) * Nat.choose d (j + 2) = d * (d - 1) * Nat.choose (d - 2) j := by
                have h1 := Nat.choose_mul (n := d) (k := j + 2) (s := 2) (by omega : 2 ≤ j + 2)
                have h2 : Nat.choose (j + 2) 2 * 2 = (j + 1) * (j + 2) := by
                  rw [Nat.choose_two_right, mul_comm]
                  have hdiv := Nat.mul_div_cancel' (Nat.even_mul_pred_self (j + 2)).two_dvd
                  rw [show j + 2 - 1 = j + 1 by omega] at hdiv ⊢
                  linarith
                have h3 : Nat.choose d 2 * 2 = d * (d - 1) := by
                  rw [Nat.choose_two_right, mul_comm]
                  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
                have h4 := congrArg (· * 2) h1
                simp only [Nat.add_sub_cancel] at h4
                calc (j + 1) * (j + 2) * Nat.choose d (j + 2)
                    = Nat.choose d (j + 2) * (Nat.choose (j + 2) 2 * 2) := by rw [h2]; ring
                  _ = Nat.choose d (j + 2) * Nat.choose (j + 2) 2 * 2 := by ring
                  _ = Nat.choose d 2 * Nat.choose (d - 2) j * 2 := h4
                  _ = (Nat.choose d 2 * 2) * Nat.choose (d - 2) j := by ring
                  _ = d * (d - 1) * Nat.choose (d - 2) j := by rw [h3]
              have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
              rw [← hd_sub]; exact_mod_cast hnat
            unfold normCoeff
            rw [hjm, hq_c, hD_c, hdm]
            field_simp [hch_d2, hch_n, hd0, hd1']
            have hj_cast : (1 - ((j + 2 : ℕ) : ℝ)) = -((j + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [hj_cast]
            linear_combination -γ (j + 2) * h.coeff (n - (j + 2)) * hch_id
          · intro j' hj' hne
            have hj'le : j' ≤ d - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [Finset.sum_eq_zero, mul_zero]
          · by_cases hmd : m ≤ d
            · rw [ite_eq_left hmd]
              by_cases h1 : d - m = 1
              · exact ite_eq_left h1
              · have h0 : d - m = 0 := by omega
                rw [ite_eq_right h1, h0, hγ0, zero_mul]
            · exact ite_eq_right hmd
          · intro j hj
            have hjle : j ≤ d - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      rw [hdiag_sz]
      exact isRealRooted_mul (isRealRooted_C _) (szego_composition hq_deg hDht_deg hq_R hDht_R hq_side)
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Section 4: Helpers and Proof of Theorem 1.3 (Smoothness, Interlacing, and Bézoutian) -/

private lemma rootMultiplicity_zero_eq_iff {p : Polynomial ℝ} (hp : p ≠ 0) (m : ℕ) :
    p.rootMultiplicity 0 = m ↔ (∀ j < m, p.coeff j = 0) ∧ p.coeff m ≠ 0 := by
  have hle_iff : ∀ k : ℕ, k ≤ p.rootMultiplicity 0 ↔ ∀ j < k, p.coeff j = 0 := fun k => by
    rw [Polynomial.le_rootMultiplicity_iff hp, map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
  constructor
  · intro heq
    refine ⟨(hle_iff m).mp (le_of_eq heq.symm), fun h0 => ?_⟩
    have hsucc : m + 1 ≤ p.rootMultiplicity 0 := (hle_iff (m + 1)).mpr fun j hj => by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact (hle_iff m).mp (le_of_eq heq.symm) j hlt
      · exact h0
    omega
  · rintro ⟨hzero, hne⟩
    have hge : m ≤ p.rootMultiplicity 0 := (hle_iff m).mpr hzero
    have hlt : ¬ (m + 1 ≤ p.rootMultiplicity 0) := fun h => hne ((hle_iff (m + 1)).mp h m (Nat.lt_succ_self m))
    omega

private lemma normCoeff_two_rootPoly_neg {d : ℕ} (hd : 2 ≤ d)
    {x : Fin d → ℝ} (hx_sum : ∑ i, x i = 0) (hx_ne : x ≠ 0) :
    normCoeff d (rootPoly x) 2 < 0 := by
  rw [normCoeff_rootPoly x hd]
  unfold eTilde
  rw [map_mul, MvPolynomial.eval_C]
  have hch_pos : (0 : ℝ) < (Nat.choose d 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  have hsq_pos : 0 < ∑ i : Fin d, (x i) ^ 2 := by
    have hex : ∃ i₀ : Fin d, x i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hx_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have he2 : 2 * MvPolynomial.eval x (MvPolynomial.esymm (Fin d) ℝ 2) = -(∑ i : Fin d, (x i) ^ 2) := by
    have hsq_id : (∑ i : Fin d, x i) ^ 2 =
        (∑ i : Fin d, (x i) ^ 2) + 2 * MvPolynomial.eval x (MvPolynomial.esymm (Fin d) ℝ 2) := by
      rw [sq, Finset.sum_mul, esymm_eval_eq_sum_prod]
      let U : Finset (Fin d × Fin d) := Finset.univ ×ˢ Finset.univ
      have hpair : ∑ i : Fin d, ∑ j : Fin d, x i * x j =
          (∑ i : Fin d, (x i) ^ 2) + ∑ p ∈ U.filter (fun p => p.1 ≠ p.2), x p.1 * x p.2 := by
        rw [← Finset.sum_product']
        have hunion : U = U.filter (fun p => p.1 = p.2) ∪ U.filter (fun p => p.1 ≠ p.2) := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun hp => (em (p.1 = p.2)).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩),
            fun h => h.elim And.left And.left⟩
        have hdisj : Disjoint (U.filter (fun p => p.1 = p.2)) (U.filter (fun p => p.1 ≠ p.2)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        change ∑ p ∈ U, x p.1 * x p.2 = _
        conv_lhs => rw [hunion]
        rw [Finset.sum_union hdisj]
        congr 1
        refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by
            rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h]))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, rfl⟩)
          (fun p hp => by rw [(Finset.mem_filter.mp hp).2, sq])
      have h2e2 : ∑ p ∈ U.filter (fun p => p.1 ≠ p.2), x p.1 * x p.2 =
          2 * ∑ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)), ∏ i ∈ s, x i := by
        have hsplit : U.filter (fun p => p.1 ≠ p.2) =
            U.filter (fun p => p.1 < p.2) ∪ U.filter (fun p => p.2 < p.1) := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hp, hne⟩
            exact (lt_or_gt_of_ne hne).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩)
          · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
            · exact ⟨hp, h.ne⟩
            · exact ⟨hp, h.ne'⟩
        have hdisj : Disjoint (U.filter (fun p => p.1 < p.2)) (U.filter (fun p => p.2 < p.1)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hlt_eq : ∑ p ∈ U.filter (fun p => p.1 < p.2), x p.1 * x p.2 =
            ∑ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin d)), ∏ i ∈ s, x i := by
          refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin d)))
            (fun p hp => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩)
            (fun p₁ hp₁ p₂ hp₂ h => by
              have h1lt : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
              have h2lt : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
              have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := h ▸ Finset.mem_insert_self _ _
              have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
              rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
              · exact absurd (h11.trans h21.symm) h1lt.ne
              · exact Prod.ext h11 h22
              · exact absurd (lt_trans h1lt (h21 ▸ h12 ▸ h2lt)) (lt_irrefl _)
              · exact absurd (h12.trans h22.symm) h1lt.ne)
            (fun s hs => by
              obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
              rcases lt_or_gt_of_ne hab with hlt | hgt
              · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩, rfl⟩
              · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hgt⟩, Finset.pair_comm b a⟩)
            (fun p hp => (Finset.prod_pair (Finset.mem_filter.mp hp).2.ne).symm)
        have hgt_eq : ∑ p ∈ U.filter (fun p => p.2 < p.1), x p.1 * x p.2 =
            ∑ p ∈ U.filter (fun p => p.1 < p.2), x p.1 * x p.2 := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1))
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              (Finset.mem_filter.mp hp).2⟩)
            (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              (Finset.mem_filter.mp hp).2⟩, rfl⟩)
            (fun p _ => mul_comm _ _)
        rw [hsplit, Finset.sum_union hdisj, hgt_eq, hlt_eq, two_mul]
      have hmul : ∑ i : Fin d, x i * ∑ j : Fin d, x j = ∑ i : Fin d, ∑ j : Fin d, x i * x j :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hmul, hpair, h2e2]
    rw [hx_sum] at hsq_id; linarith
  have he2_neg : MvPolynomial.eval x (MvPolynomial.esymm (Fin d) ℝ 2) < 0 := by linarith
  have h1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [h1, one_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hch_pos) he2_neg

private lemma normCoeff_inIntHPlus_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {g : Polynomial ℝ} (hg : InIntHPlus d g) :
    normCoeff d g 2 < 0 ∧ ∀ k, 2 ≤ k → k ≤ d → normCoeff d g k ≠ 0 := by
  obtain ⟨_, _, _, r, hr_anti, hr_pos, hg_eq⟩ := hg
  by_cases hd2 : d = 2
  · subst hd2
    have hsum : ∑ i : Fin 1, r i = r 0 := by simp
    have hprod : ∏ i : Fin 1, (X - C (r i)) = X - C (r 0) := by simp
    have hg2 : g = X ^ 2 - C ((r 0) ^ 2) := by
      rw [hg_eq, hsum, hprod, map_pow]; ring
    have hc2 : normCoeff 2 g 2 = -(r 0) ^ 2 := by
      unfold normCoeff
      rw [hg2, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
      simp
    have hneg : normCoeff 2 g 2 < 0 := by rw [hc2]; linarith [sq_pos_of_pos (hr_pos 0)]
    refine ⟨hneg, fun k hk2 hkd => ?_⟩
    have hk : k = 2 := by omega
    subst hk; exact hneg.ne
  · have hd3 : 3 ≤ d := by omega
    have hDg := proof_lem_2_3_Dg_interlace hd3 r hr_anti hr_pos
    have hall : ∀ k, 2 ≤ k → k ≤ d → 0 < (-1 : ℝ) ^ (k - 1) * normCoeff d g k := fun k hk2 hkd => by
      have := hDg.2.2.2.2 k hk2 hkd; rwa [← hg_eq] at this
    have h2 : normCoeff d g 2 < 0 := by
      have hpos := hall 2 le_rfl hd; norm_num at hpos; linarith
    exact ⟨h2, fun k hk2 hkd h0 => by have := hall k hk2 hkd; rw [h0, mul_zero] at this; exact lt_irrefl 0 this⟩

private lemma TgOp_deriv_identity {d : ℕ} (hd : 2 ≤ d) (g h : Polynomial ℝ) :
    (TgOp d d g h).derivative =
      C (d : ℝ) *
        TgOp (d - 1) (d - 1) (C ((d : ℝ)⁻¹) * g.derivative) (C ((d : ℝ)⁻¹) * h.derivative) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext m
  rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, TgOp_coeff, TgOp_coeff]
  by_cases hm : m ≤ d - 1
  · set k : ℕ := d - 1 - m
    have hkm : d - (m + 1) = k := by omega
    have hkd : k ≤ d - 1 := Nat.sub_le (d - 1) m
    rw [ite_eq_left (by omega : m + 1 ≤ d), ite_eq_left hm, hkm]
    by_cases hk1 : k = 1
    · simp [hk1]
    · rw [ite_eq_right hk1, ite_eq_right hk1]
      have hch_d : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hch_d1 : (Nat.choose (d - 1) k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
      have hden : 1 - (k : ℝ) ≠ 0 := by
        intro h0; have : (k : ℝ) = (1 : ℕ) := by push_cast; linarith
        exact hk1 (Nat.cast_injective this)
      -- Identity: `(d - k) * C(d, k) = d * C(d - 1, k)`.
      have hch_id : ((m + 1 : ℕ) : ℝ) * (Nat.choose d k : ℝ) = (d : ℝ) * (Nat.choose (d - 1) k : ℝ) := by
        have hnat : (d - k) * Nat.choose d k = d * Nat.choose (d - 1) k := by
          have h1 := Nat.choose_mul (n := d) (k := d - k) (s := 1) (by omega : 1 ≤ d - k)
          simp only [Nat.choose_one_right] at h1
          rw [Nat.choose_symm (by omega : k ≤ d),
            show d - k - 1 = d - 1 - k by omega,
            Nat.choose_symm hkd] at h1
          linarith
        have hdm : d - k = m + 1 := by omega
        rw [hdm] at hnat
        exact_mod_cast hnat
      unfold normCoeff
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
        Polynomial.coeff_derivative, show d - 1 - k = m by omega, show d - k = m + 1 by omega]
      have hm1_cast : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      simp_rw [hm1_cast]
      field_simp [hch_d, hch_d1, hden, hd0]
      linear_combination -g.coeff (m + 1) * h.coeff (m + 1) * hch_id
  · rw [ite_eq_right (by omega : ¬ m + 1 ≤ d), ite_eq_right hm, zero_mul, mul_zero]

private lemma slicePoly_neg_one_deriv {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (slicePoly p x (fun _ => -1)).derivative = -slicePoly (dirDerivOne p) x (fun _ => -1) := by
  rw [slicePoly_pderiv_eval]
  unfold dirDerivOne
  have hsum : slicePoly (∑ i : Fin n, MvPolynomial.pderiv i p) x (fun _ => -1) =
      ∑ i : Fin n, slicePoly (MvPolynomial.pderiv i p) x (fun _ => -1) := map_sum _ _ _
  rw [hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp

private lemma bezoutian_diag_eq {d : ℕ} (hd : 2 ≤ d) (P : Polynomial ℝ) (hPdeg : P.natDegree ≤ d) :
    let Q := polarDeriv d P
    let M := bezoutianMatrix (d - 1) P.derivative (-Q)
    (∀ s t : ℝ, s ≠ t →
      (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), M i j * s ^ i.val * t ^ j.val) =
        (d : ℝ) * ((P.eval s * P.derivative.eval t - P.derivative.eval s * P.eval t) / (s - t)) -
          P.derivative.eval s * P.derivative.eval t) ∧
    (∀ t : ℝ,
      (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), M i j * t ^ i.val * t ^ j.val) =
        (d : ℝ) * ((P.derivative.eval t) ^ 2 - P.eval t * P.derivative.derivative.eval t) -
          (P.derivative.eval t) ^ 2) := by
  intro Q M
  have hP'_deg : P.derivative.natDegree ≤ d - 1 :=
    le_trans (Polynomial.natDegree_derivative_le P) (Nat.sub_le_sub_right hPdeg 1)
  have hQ_deg : (-Q).natDegree ≤ d - 1 := by
    rw [Polynomial.natDegree_neg]
    exact polarDeriv_natDegree_le (by omega) hPdeg
  have hmul_id : ∀ s t : ℝ,
      (s - t) * (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), M i j * s ^ i.val * t ^ j.val) =
        (d : ℝ) * (P.eval s * P.derivative.eval t - P.derivative.eval s * P.eval t) -
          (s - t) * (P.derivative.eval s * P.derivative.eval t) := by
    intro s t
    rw [bezoutian_eval_eq hP'_deg hQ_deg s t]
    simp only [Q, polarDeriv, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hne : ∀ s t : ℝ, s ≠ t →
      (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), M i j * s ^ i.val * t ^ j.val) =
        (d : ℝ) * ((P.eval s * P.derivative.eval t - P.derivative.eval s * P.eval t) / (s - t)) -
          P.derivative.eval s * P.derivative.eval t := by
    intro s t hst
    have hsub : s - t ≠ 0 := sub_ne_zero.mpr hst
    apply mul_left_cancel₀ hsub
    rw [hmul_id s t]
    field_simp [hsub]
  refine ⟨hne, fun t => ?_⟩
  -- Differentiate `hmul_id · t` with respect to `s` at `s = t` via `HasDerivAt.unique`.
  let Bpoly : Polynomial ℝ :=
    ∑ i : Fin (d - 1), ∑ j : Fin (d - 1), C (M i j * t ^ j.val) * X ^ i.val
  have hBpoly_eval : ∀ s : ℝ, Bpoly.eval s = ∑ i : Fin (d - 1), ∑ j : Fin (d - 1), M i j * s ^ i.val * t ^ j.val := by
    intro s
    simp only [Bpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let lhsP : Polynomial ℝ := (X - C t) * Bpoly
  let rhsP : Polynomial ℝ :=
    C (d : ℝ) * (P * C (P.derivative.eval t) - P.derivative * C (P.eval t)) -
      (X - C t) * (P.derivative * C (P.derivative.eval t))
  have hpoly_eq : lhsP = rhsP := by
    refine Polynomial.funext fun s => ?_
    simp only [lhsP, rhsP, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, hBpoly_eval s]
    exact hmul_id s t
  have hder := congrArg (fun f => f.derivative.eval t) hpoly_eq
  simp only [lhsP, rhsP, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, mul_zero, add_zero, zero_mul,
    zero_add, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, hBpoly_eval t] at hder
  linarith

private lemma exists_injective_zeroSum_approx {d : ℕ} (hd : 2 ≤ d)
    (x : Fin d → ℝ) (hx_sum : ∑ i, x i = 0) (hx_ne : x ≠ 0) :
    ∃ xk : ℕ → Fin d → ℝ,
      (∀ k, ∑ i, xk k i = 0) ∧
      (∀ k, xk k ≠ 0) ∧
      (∀ k, Function.Injective (xk k)) ∧
      Tendsto xk atTop (𝓝 x) := by
  let v : Fin d → ℝ := fun i => (i.val : ℝ) - ((d : ℝ) - 1) / 2
  have hv_inj : Function.Injective v := fun i j h => by
    have h1 : (i.val : ℝ) = (j.val : ℝ) := by dsimp only [v] at h; linarith
    exact Fin.ext (Nat.cast_injective h1)
  have hv_sum : ∑ i : Fin d, v i = 0 := by
    dsimp only [v]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum_id : ∑ i : Fin d, (i.val : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ i ∈ Finset.range d, i = d * (d - 1) := by
        have := Finset.sum_range_id_mul_two d; linarith
      have hfin : ∑ i : Fin d, (i.val : ℝ) = ((∑ i ∈ Finset.range d, i : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) d]
      have hreal : 2 * ((∑ i ∈ Finset.range d, i : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
        have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
        rw [← hsub]; exact_mod_cast hnat
      rw [hfin]; linarith
    rw [hsum_id]; ring
  let pairs : Finset (Fin d × Fin d) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
  let bad : Finset ℝ := (pairs.image (fun p => -(x p.1 - x p.2) / (v p.1 - v p.2))).filter (fun r => 0 < r)
  let δ1 : ℝ := ‖x‖ / (2 * (‖v‖ + 1))
  have hδ1_pos : 0 < δ1 := div_pos (norm_pos_iff.mpr hx_ne) (by positivity)
  let δ : ℝ := if hne : bad.Nonempty then min δ1 (bad.min' hne / 2) else δ1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · exact lt_min hδ1_pos (half_pos (Finset.mem_filter.mp (Finset.min'_mem bad hne)).2)
    · exact hδ1_pos
  have hδ_le1 : δ ≤ δ1 := by dsimp only [δ]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hδ_lt_bad : ∀ r ∈ bad, δ < r := fun r hr => by
    have hne : bad.Nonempty := ⟨r, hr⟩
    have hr_pos : 0 < r := (Finset.mem_filter.mp hr).2
    have hmin_le : bad.min' hne ≤ r := Finset.min'_le bad r hr
    have hmin_pos : 0 < bad.min' hne := (Finset.mem_filter.mp (Finset.min'_mem bad hne)).2
    have h1 : δ ≤ bad.min' hne / 2 := by dsimp only [δ]; rw [dite_eq_left hne]; exact min_le_right _ _
    linarith
  let eps : ℕ → ℝ := fun k => δ / ((k : ℝ) + 1)
  have heps_pos : ∀ k, 0 < eps k := fun k => div_pos hδ_pos (by positivity)
  have heps_le : ∀ k, eps k ≤ δ := fun k => div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let xk : ℕ → Fin d → ℝ := fun k i => x i + eps k * v i
  refine ⟨xk, ?_, ?_, ?_, ?_⟩
  · intro k
    simp only [xk, Finset.sum_add_distrib, ← Finset.mul_sum, hx_sum, hv_sum, mul_zero, add_zero]
  · intro k h0
    have hvec : x = -(eps k • v) := by
      ext i
      have hi := congrFun h0 i
      simp only [xk, Pi.zero_apply] at hi
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hnorm : ‖x‖ = eps k * ‖v‖ := by
      rw [hvec, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (heps_pos k)]
    have hle : eps k * ‖v‖ ≤ δ1 * ‖v‖ := mul_le_mul_of_nonneg_right (le_trans (heps_le k) hδ_le1) (norm_nonneg v)
    have hlt : δ1 * ‖v‖ < ‖x‖ := by
      dsimp only [δ1]
      have hpos : 0 < 2 * (‖v‖ + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      nlinarith [norm_nonneg v]
    linarith
  · intro k i j hij
    by_contra hne
    have hveq : v i - v j ≠ 0 := sub_ne_zero.mpr (hv_inj.ne hne)
    have heps_eq : eps k = -(x i - x j) / (v i - v j) := by
      dsimp only [xk] at hij
      field_simp [hveq]; linarith
    have hmem : eps k ∈ bad := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩, heps_eq.symm⟩,
        heps_pos k⟩
    linarith [hδ_lt_bad (eps k) hmem, heps_le k]
  · rw [tendsto_pi_nhds]
    intro i
    simpa [xk, zero_mul, add_zero] using
      tendsto_const_nhds (x := x i).add (heps_lim.mul (tendsto_const_nhds (x := v i)))

/-- Theorem 1.3: Root simplicity, real projective smoothness away from `{e_1 = 0}`, exact
`0`-multiplicity, strict interlacing of `Q` and `P'`, and exact PSD Bézoutian decomposition. -/
theorem proof_thm_1_3_smoothness_bezout
    {d : ℕ} (hd : 2 ≤ d)
    (g : Polynomial ℝ) (hg : InIntHPlus d g) :
    (∀ y : Fin d → ℝ, y ≠ 0 → (∑ i, y i) ≠ 0 →
      MvPolynomial.eval y (hookPolyPg d d g) = 0 →
      ∃ i : Fin d, MvPolynomial.eval y (MvPolynomial.pderiv i (hookPolyPg d d g)) ≠ 0) ∧
    (∀ x : Fin d → ℝ, ∑ i, x i = 0 → x ≠ 0 →
      let P := TgOp d d g (rootPoly x)
      let Q := polarDeriv d P
      let M := bezoutianMatrix (d - 1) P.derivative (-Q)
      (∀ ξ : ℝ, ξ ≠ 0 → P.eval ξ = 0 → P.derivative.eval ξ ≠ 0) ∧
      P.rootMultiplicity 0 = (rootPoly x).rootMultiplicity 0 ∧
      (Function.Injective x →
        P.derivative =
          Polynomial.C (d : ℝ) *
            TgOp (d - 1) (d - 1) (Polynomial.C ((d : ℝ)⁻¹) * g.derivative)
              (Polynomial.C ((d : ℝ)⁻¹) * (rootPoly x).derivative) ∧
        Q =
          Polynomial.C (-(1 / ((d : ℝ) * ((d : ℝ) - 1)))) *
            szegoComp (d - 2) (polarDeriv d g) (polarDeriv d (rootPoly x)) ∧
        P.derivative.natDegree = d - 1 ∧ IsRealRooted P.derivative ∧ P.derivative.roots.Nodup ∧
        Q.natDegree = d - 2 ∧ IsRealRooted Q ∧ Q.roots.Nodup ∧
        ∃ (t : Fin (d - 1) → ℝ) (s : Fin (d - 2) → ℝ),
          StrictMono t ∧ (∀ j, P.derivative.eval (t j) = 0) ∧
          StrictMono s ∧ (∀ j, Q.eval (s j) = 0) ∧
          ∀ (j : Fin (d - 2)) (j1 j2 : Fin (d - 1)),
            j1.val = j.val → j2.val = j.val + 1 → t j1 < s j ∧ s j < t j2) ∧
      M.PosSemidef ∧
      (∀ s t : ℝ, s ≠ t →
        (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), M i j * s ^ i.val * t ^ j.val) =
          (d : ℝ) * ((P.eval s * P.derivative.eval t - P.derivative.eval s * P.eval t) / (s - t)) -
            P.derivative.eval s * P.derivative.eval t) ∧
      (∀ t : ℝ,
        MvPolynomial.eval (fun i => x i - t) (mixedDerivOne (hookPolyPg d d g)) =
          (1 / (d : ℝ)) *
            (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), M i j * t ^ i.val * t ^ j.val) +
          (1 / (d : ℝ)) * (P.derivative.eval t) ^ 2 ∧
        0 ≤ MvPolynomial.eval (fun i => x i - t) (mixedDerivOne (hookPolyPg d d g)))) := by
  have hg_top : g.coeff d = 1 := by rw [← hg.2.2.1]; exact hg.2.1.leadingCoeff
  have ⟨hg_nc2_neg, hg_nc_ne⟩ := normCoeff_inIntHPlus_ne_zero hd hg
  -- First establish hyperbolicity of `hookPolyPg d d g` and nonzero root simplicity for all `d ≥ 2`.
  have hP_monic_deg : ∀ x : Fin d → ℝ,
      (TgOp d d g (rootPoly x)).Monic ∧ (TgOp d d g (rootPoly x)).natDegree = d := by
    intro x
    have htop : (TgOp d d g (rootPoly x)).coeff d = 1 := by
      rw [TgOp_coeff, ite_eq_left le_rfl, Nat.sub_self, ite_eq_right (by omega)]
      unfold normCoeff
      have hx_top : (rootPoly x).coeff d = 1 := by
        have hlc := (rootPoly_monic x).leadingCoeff
        rwa [Polynomial.leadingCoeff, rootPoly_natDegree x] at hlc
      simp [hg_top, hx_top]
    have hdeg : (TgOp d d g (rootPoly x)).natDegree = d :=
      le_antisymm (TgOp_natDegree_le d d _ _) (Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩
  have h_hyp_and_simple :
      IsHyperbolic (hookPolyPg d d g) (fun _ => 1) ∧
      (∀ x : Fin d → ℝ, ∑ i, x i = 0 → x ≠ 0 →
        ∀ ξ : ℝ, ξ ≠ 0 →
          (TgOp d d g (rootPoly x)).eval ξ = 0 →
          (TgOp d d g (rootPoly x)).derivative.eval ξ ≠ 0) := by
    by_cases hd2 : d = 2
    · subst hd2
      have ⟨_, _, _, r, _, hr_pos, hg_eq⟩ := hg
      have hg2 : g = X ^ 2 - C ((r 0) ^ 2) := by
        rw [hg_eq]; simp [map_pow]; ring
      have hTg2 : ∀ x : Fin 2 → ℝ, ∑ i, x i = 0 →
          TgOp 2 2 g (rootPoly x) = X ^ 2 - C ((r 0) ^ 2 * (x 0) ^ 2) := by
        intro x hx_sum
        have hx1 : x 1 = -x 0 := by rw [Fin.sum_univ_two] at hx_sum; linarith
        have hrp2 : rootPoly x = X ^ 2 - C ((x 0) ^ 2) := by
          unfold rootPoly; rw [Fin.prod_univ_two, hx1, map_neg, map_pow]; ring
        ext k
        rw [TgOp_coeff]
        rcases k with _ | _ | _ | k
        · simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, show (2 : ℕ) ≠ 1 by decide]
          unfold normCoeff
          rw [hg2, hrp2, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
            Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
            Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
          norm_num; ring
        · rw [ite_eq_left (by omega), ite_eq_left (rfl : 2 - (0 + 1) = 1),
            Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_succ]
          norm_num
        · rw [ite_eq_left le_rfl, Nat.sub_self, ite_eq_right (by omega)]
          unfold normCoeff
          rw [hg2, hrp2, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_succ,
            Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_succ,
            Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_succ]
          norm_num
        · rw [ite_eq_right (by omega), Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            ite_eq_right (by omega), Polynomial.coeff_C, ite_eq_right (by omega), sub_self]
      refine ⟨?_, ?_⟩
      · rw [hookPolyPg_hyperbolic_iff_preserver le_rfl hg.1 hg_top]
        intro x hx_sum
        rw [hTg2 x hx_sum]
        have hfac : X ^ 2 - C ((r 0) ^ 2 * (x 0) ^ 2) =
            (X - C (r 0 * x 0)) * (X + C (r 0 * x 0)) := by simp only [map_mul, map_pow]; ring
        rw [hfac]
        exact isRealRooted_mul (isRealRooted_X_sub_C _) (isRealRooted_X_add_C _)
      · intro x hx_sum _ ξ hξ _
        rw [hTg2 x hx_sum, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
          sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        norm_num
        exact hξ
    · have hd3 : 3 ≤ d := by omega
      have hhyp := hookPolyPg_hyperbolic_of_inIntHPlus hd3 g hg
      exact ⟨hhyp, fun x hx_sum hx_ne ξ hξ hP0 hP1 =>
        nonzero_root_simple_of_hyperbolic hd3 hg hhyp hx_sum hx_ne hξ hP0 hP1⟩
  have hhyp := h_hyp_and_simple.1
  have hsimple := h_hyp_and_simple.2
  have hP_real : ∀ x : Fin d → ℝ, ∑ i, x i = 0 → IsRealRooted (TgOp d d g (rootPoly x)) :=
    (hookPolyPg_hyperbolic_iff_preserver hd hg.1 hg_top).mp hhyp
  -- Part 1: Real projective smoothness away from `{e_1 = 0}`.
  have hpart1 : ∀ y : Fin d → ℝ, y ≠ 0 → (∑ i, y i) ≠ 0 →
      MvPolynomial.eval y (hookPolyPg d d g) = 0 →
      ∃ i : Fin d, MvPolynomial.eval y (MvPolynomial.pderiv i (hookPolyPg d d g)) ≠ 0 := by
    intro y _ hy_sum hy0
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set s : ℝ := (∑ i : Fin d, y i) / (d : ℝ)
    have hs_ne : s ≠ 0 := div_ne_zero hy_sum hd0
    let x : Fin d → ℝ := fun i => y i - s
    have hx_sum : ∑ i : Fin d, x i = 0 := by
      simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, s]
      field_simp [hd0]; ring
    have hx_ne : x ≠ 0 := by
      intro h0
      have hy_const : y = fun _ => s := by
        ext i; have hi := congrFun h0 i; simp only [x, Pi.zero_apply] at hi; linarith
      have hslice0 := hookPolyPg_slice_eq_TgOp (by omega) le_rfl g (0 : Fin d → ℝ) (by simp)
      have hTg0 : TgOp d d g (rootPoly (0 : Fin d → ℝ)) = X ^ d := by
        have hrp0 : rootPoly (0 : Fin d → ℝ) = X ^ d := by simp [rootPoly]
        rw [hrp0]
        ext k
        rw [TgOp_coeff]
        by_cases hkd : k ≤ d
        · rw [ite_eq_left hkd]
          by_cases hk : k = d
          · subst hk; simp [normCoeff, hg_top]
          · by_cases h1 : d - k = 1
            · rw [ite_eq_left h1, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
            · rw [ite_eq_right h1, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
              unfold normCoeff; rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]; simp
        · rw [ite_eq_right hkd, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
      have hev_s := congrArg (fun p => p.eval (-s)) hslice0
      rw [hTg0, Polynomial.eval_mul, Polynomial.eval_C, slicePoly_eval, Polynomial.eval_pow,
        Polynomial.eval_X] at hev_s
      have harg : (fun j : Fin d => (0 : Fin d → ℝ) j + (-1 : ℝ) * -s) = fun _ => s := by
        ext j; simp
      rw [harg, ← hy_const, hy0, mul_zero] at hev_s
      exact pow_ne_zero d (neg_ne_zero.mpr hs_ne) hev_s.symm
    have hslice := hookPolyPg_slice_eq_TgOp (by omega) le_rfl g x hx_sum
    have hP0 : (TgOp d d g (rootPoly x)).eval (-s) = 0 := by
      rw [← hslice, Polynomial.eval_mul, Polynomial.eval_C, slicePoly_eval]
      have hvec : (fun j => x j + (-1 : ℝ) * -s) = y := by ext j; dsimp only [x]; ring
      rw [hvec, hy0, mul_zero]
    have hP1 : (TgOp d d g (rootPoly x)).derivative.eval (-s) ≠ 0 :=
      hsimple x hx_sum hx_ne (-s) (neg_ne_zero.mpr hs_ne) hP0
    by_contra hall
    push Not at hall
    apply hP1
    rw [← hslice, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      slicePoly_pderiv_eval, Polynomial.eval_finsetSum]
    have hsum0 : ∑ i : Fin d, (C (-1 : ℝ) * slicePoly (MvPolynomial.pderiv i (hookPolyPg d d g)) x (fun _ => -1)).eval (-s) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, slicePoly_eval]
      have hvec : (fun j => x j + (-1 : ℝ) * -s) = y := by ext j; dsimp only [x]; ring
      rw [hvec, hall i, mul_zero]
    rw [hsum0, mul_zero]
  -- Core sub-facts for Part 2 (broken out cleanly so `PosSemidef` approximation can reuse the injective case!).
  have hmult0 : ∀ x : Fin d → ℝ, ∑ i, x i = 0 → x ≠ 0 →
      (TgOp d d g (rootPoly x)).rootMultiplicity 0 = (rootPoly x).rootMultiplicity 0 := by
    intro x hx_sum hx_ne
    set P := TgOp d d g (rootPoly x)
    set m := (rootPoly x).rootMultiplicity 0
    have hrp_ne : rootPoly x ≠ 0 := (rootPoly_monic x).ne_zero
    have hP_ne : P ≠ 0 := (hP_monic_deg x).1.ne_zero
    have hm_le : m ≤ d - 2 := by
      have hm_eq : m = (Finset.univ.filter (fun i : Fin d => x i = 0)).card := by
        have hr : (rootPoly x).roots = Multiset.map x Finset.univ.val := by
          unfold rootPoly
          have haux : ∀ (S : Finset (Fin d)), (∏ i ∈ S, (X - C (x i))).roots = S.val.map x := by
            intro S; classical
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.prod_insert ha,
                Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
                  (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)),
                Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons]
              rfl
          exact haux Finset.univ
        rw [show m = (rootPoly x).roots.count 0 from (Polynomial.count_roots (rootPoly x)).symm, hr,
          Multiset.count_map]
        have hfeq : Finset.univ.val.filter (fun i => 0 = x i) = (Finset.univ.filter (fun i => x i = 0)).val := by
          rw [Finset.filter_val]; exact Multiset.filter_congr fun i _ => eq_comm
        rw [hfeq]; rfl
      -- At least two coordinates of `x` are nonzero (since `∑ x = 0` and `x ≠ 0`).
      have hnz_ge2 : 2 ≤ (Finset.univ.filter (fun i : Fin d => ¬ (x i = 0))).card := by
        by_contra hlt
        by_cases h0 : (Finset.univ.filter (fun i : Fin d => ¬ (x i = 0))).card = 0
        · apply hx_ne; ext i; simp only [Pi.zero_apply]; by_contra hi
          have hmem : i ∈ Finset.univ.filter (fun j : Fin d => ¬ (x j = 0)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have := Finset.card_pos.mpr ⟨i, hmem⟩; omega
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ.filter (fun i : Fin d => ¬ (x i = 0))).card = 1)
          have hsum0 : ∑ i : Fin d, x i = x i₀ := by
            rw [Finset.sum_eq_single i₀]
            · intro i _ hne; by_contra hi
              have : i ∈ ({i₀} : Finset (Fin d)) := hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              exact hne (Finset.mem_singleton.mp this)
            · intro h; exact absurd (Finset.mem_univ i₀) h
          have hi₀0 : x i₀ = 0 := hsum0 ▸ hx_sum
          have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin d => ¬ (x i = 0)) :=
            hi₀.symm ▸ Finset.mem_singleton_self i₀
          exact (Finset.mem_filter.mp hi₀_mem).2 hi₀0
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d))) (p := fun i => x i = 0)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have ⟨hzero_rp, hne_rp⟩ := (rootMultiplicity_zero_eq_iff hrp_ne m).mp rfl
    rw [rootMultiplicity_zero_eq_iff hP_ne m]
    refine ⟨fun j hj => ?_, ?_⟩
    · dsimp only [P]
      rw [TgOp_coeff, ite_eq_left (by omega), ite_eq_right (by omega)]
      unfold normCoeff
      rw [show d - (d - j) = j by omega, hzero_rp j hj, zero_div, mul_zero, zero_div]
    · dsimp only [P]
      rw [TgOp_coeff, ite_eq_left (by omega), ite_eq_right (by omega)]
      have hch_d : (Nat.choose d (d - m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hden : 1 - ((d - m : ℕ) : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ ((d - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - m)
        linarith
      have hnc_g : normCoeff d g (d - m) ≠ 0 := hg_nc_ne (d - m) (by omega) (by omega)
      have hnc_rp : normCoeff d (rootPoly x) (d - m) ≠ 0 := by
        unfold normCoeff; rw [show d - (d - m) = m by omega]; exact div_ne_zero hne_rp hch_d
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hch_d hnc_g) hnc_rp) hden
  -- Injective case: derivative identity, polar-deriv identity, strict interlacing, and PSD Bézoutian!
  have hinj_core : ∀ x : Fin d → ℝ, ∑ i, x i = 0 → x ≠ 0 → Function.Injective x →
      let P := TgOp d d g (rootPoly x)
      let Q := polarDeriv d P
      (P.derivative =
          C (d : ℝ) *
            TgOp (d - 1) (d - 1) (C ((d : ℝ)⁻¹) * g.derivative) (C ((d : ℝ)⁻¹) * (rootPoly x).derivative) ∧
        Q = C (-(1 / ((d : ℝ) * ((d : ℝ) - 1)))) * szegoComp (d - 2) (polarDeriv d g) (polarDeriv d (rootPoly x)) ∧
        P.derivative.natDegree = d - 1 ∧ IsRealRooted P.derivative ∧ P.derivative.roots.Nodup ∧
        Q.natDegree = d - 2 ∧ IsRealRooted Q ∧ Q.roots.Nodup ∧
        ∃ (t : Fin (d - 1) → ℝ) (s : Fin (d - 2) → ℝ),
          StrictMono t ∧ (∀ j, P.derivative.eval (t j) = 0) ∧
          StrictMono s ∧ (∀ j, Q.eval (s j) = 0) ∧
          ∀ (j : Fin (d - 2)) (j1 j2 : Fin (d - 1)),
            j1.val = j.val → j2.val = j.val + 1 → t j1 < s j ∧ s j < t j2) ∧
      (bezoutianMatrix (d - 1) P.derivative (-Q)).PosSemidef := by
    intro x hx_sum hx_ne hx_inj P Q
    have hP_mon := (hP_monic_deg x).1
    have hP_deg := (hP_monic_deg x).2
    have hP_ne : P ≠ 0 := hP_mon.ne_zero
    have hP_R : IsRealRooted P := hP_real x hx_sum
    have hP_nd : P.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro r
      rw [Polynomial.count_roots]
      by_cases hr0 : r = 0
      · subst hr0
        rw [hmult0 x hx_sum hx_ne]
        have hr_eq : (rootPoly x).roots = Multiset.map x Finset.univ.val := by
          unfold rootPoly
          have haux : ∀ (S : Finset (Fin d)), (∏ i ∈ S, (X - C (x i))).roots = S.val.map x := by
            intro S; classical
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.prod_insert ha,
                Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
                  (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)),
                Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons]
              rfl
          exact haux Finset.univ
        rw [← Polynomial.count_roots, hr_eq]
        exact Multiset.nodup_iff_count_le_one.mp (Multiset.Nodup.map hx_inj (Finset.nodup _)) 0
      · by_contra hgt
        have hge2 : 2 ≤ P.rootMultiplicity r := by omega
        obtain ⟨R, hR⟩ := (Polynomial.le_rootMultiplicity_iff hP_ne).mp hge2
        have hP0 : P.eval r = 0 := by rw [hR]; simp
        have hP1 : P.derivative.eval r = 0 := by
          rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]; simp
        exact hsimple x hx_sum hx_ne r hr0 hP0 hP1
    have hQ_eq : Q = C (-(1 / ((d : ℝ) * ((d : ℝ) - 1)))) *
        szegoComp (d - 2) (polarDeriv d g) (polarDeriv d (rootPoly x)) :=
      (proof_lem_2_2_subspace hd g (rootPoly x) 0 hg.1 (rootPoly_mem_polyZeroSum (by omega) x hx_sum) (zero_mem _)).2.2
    -- Leading coefficient of `-Q` is strictly positive: `d * (d - 1) * normCoeff d g 2 * normCoeff d (rootPoly x) 2 > 0`.
    have hQ_deg_le : Q.natDegree ≤ d - 2 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      dsimp only [Q]; rw [polarDeriv_coeff]
      by_cases hmd : m = d
      · subst hmd; simp
      · by_cases hmd1 : m = d - 1
        · subst hmd1
          rw [((polyZeroSum_iff (by omega)).mp (TgOp_mem_polyZeroSum (by omega) g (rootPoly x))).2, mul_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_deg.le (by omega)), mul_zero]
    have hQ_c_top : Q.coeff (d - 2) = -((d : ℝ) * ((d : ℝ) - 1) * normCoeff d g 2 * normCoeff d (rootPoly x) 2) := by
      dsimp only [Q, P]
      rw [polarDeriv_coeff, TgOp_coeff, ite_eq_left (by omega), show d - (d - 2) = 2 by omega,
        ite_eq_right (by omega)]
      have hdm : (d : ℝ) - ((d - 2 : ℕ) : ℝ) = 2 := by rw [Nat.cast_sub hd]; norm_num
      have hch2 : (Nat.choose d 2 : ℝ) * 2 = (d : ℝ) * ((d : ℝ) - 1) := by
        have hnat : Nat.choose d 2 * 2 = d * (d - 1) := by
          rw [Nat.choose_two_right, mul_comm]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
        have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
        rw [← hsub]; exact_mod_cast hnat
      rw [hdm]
      have h12 : (1 : ℝ) - (2 : ℕ) = -1 := by norm_num
      rw [h12, div_eq_mul_inv, inv_neg, inv_one, mul_neg_one]
      linear_combination -(normCoeff d g 2 * normCoeff d (rootPoly x) 2) * hch2
    have hQ_c_neg : Q.coeff (d - 2) < 0 := by
      rw [hQ_c_top]
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hd_pos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
      have hprod_pos : 0 < normCoeff d g 2 * normCoeff d (rootPoly x) 2 :=
        mul_pos_of_neg_of_neg hg_nc2_neg (normCoeff_two_rootPoly_neg hd hx_sum hx_ne)
      nlinarith
    have hQ_deg : Q.natDegree = d - 2 :=
      le_antisymm hQ_deg_le (Polynomial.le_natDegree_of_ne_zero hQ_c_neg.ne)
    have hQ_ne : Q ≠ 0 := by intro h0; rw [h0] at hQ_c_neg; simp at hQ_c_neg
    -- Order the `d` strictly distinct real roots of `P`: `u_0 < ... < u_{d-1}`.
    have hP_card : P.roots.toFinset.card = d := by
      rw [Multiset.toFinset_card_of_nodup hP_nd, isRealRooted_iff_card_roots.mp hP_R, hP_deg]
    let u : Fin d → ℝ := P.roots.toFinset.orderEmbOfFin hP_card
    have hu_mono : StrictMono u := (P.roots.toFinset.orderEmbOfFin hP_card).strictMono
    have hu_roots : ∀ i : Fin d, P.eval (u i) = 0 := fun i =>
      (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hP_card i))
    have hP_fac : P = ∏ i : Fin d, (X - C (u i)) := by
      have hsplit := isRealRooted_eq_C_mul_prod_roots hP_R
      rw [hP_mon.leadingCoeff, map_one, one_mul] at hsplit
      have hroots_eq : P.roots = (Finset.univ.image u).val := by
        have hS : Finset.univ.image u = P.roots.toFinset := by
          refine Finset.eq_of_subset_of_card_le (fun r hr => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
            exact Finset.orderEmbOfFin_mem _ hP_card i) ?_
          rw [Finset.card_image_of_injective _ hu_mono.injective, Finset.card_fin, hP_card]
        rw [hS, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hP_nd]
      rw [hsplit, hroots_eq]
      change (∏ r ∈ Finset.univ.image u, (X - C r)) = _
      exact Finset.prod_image (fun i _ j _ h => hu_mono.injective h)
    -- Apply Rolle (`rolle_distinct_roots`) to get the `d - 1` strictly distinct roots `t` of `P'`.
    obtain ⟨t, ht_mono, ht_roots, ht_between⟩ := rolle_distinct_roots P u hu_mono hu_roots
    have hP'_deg : P.derivative.natDegree = d - 1 := by
      have hP_deg' : P.natDegree = d := hP_deg
      rw [natDegree_derivative_real (by omega : 1 ≤ P.natDegree), hP_deg']
    have hP'_top : P.derivative.coeff (d - 1) = (d : ℝ) := by
      rw [Polynomial.coeff_derivative, show d - 1 + 1 = d by omega]
      have hlc := hP_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hP_deg] at hlc
      rw [hlc, one_mul]; rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    have hP'_ne : P.derivative ≠ 0 := by
      intro h0; rw [h0] at hP'_top; simp at hP'_top; exact (Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0) hP'_top.symm
    let St : Finset ℝ := Finset.univ.image t
    have hSt_card : St.card = d - 1 := by
      rw [Finset.card_image_of_injective _ ht_mono.injective, Finset.card_fin]
    have hSt_sub : St ⊆ P.derivative.roots.toFinset := by
      intro r hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP'_ne).mpr (ht_roots j))
    have h1' : d - 1 ≤ P.derivative.roots.toFinset.card := hSt_card ▸ Finset.card_le_card hSt_sub
    have h2' : P.derivative.roots.toFinset.card ≤ P.derivative.roots.card := Multiset.toFinset_card_le _
    have h3' : P.derivative.roots.card ≤ d - 1 := hP'_deg ▸ Polynomial.card_roots' _
    have hP'_R : IsRealRooted P.derivative := isRealRooted_iff_card_roots.mpr (by omega)
    have hP'_nd : P.derivative.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
    have hSt_eq : St = P.derivative.roots.toFinset := Finset.eq_of_subset_of_card_le hSt_sub (by omega)
    have hP'_fac : P.derivative = C (d : ℝ) * ∏ j : Fin (d - 1), (X - C (t j)) := by
      have hsplit := isRealRooted_eq_C_mul_prod_roots hP'_R
      have hlc : P.derivative.leadingCoeff = (d : ℝ) := by rw [Polynomial.leadingCoeff, hP'_deg, hP'_top]
      rw [hlc] at hsplit
      have hroots_eq : P.derivative.roots = St.val := by
        rw [hSt_eq, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hP'_nd]
      rw [hsplit, hroots_eq]
      congr 1
      change (∏ r ∈ Finset.univ.image t, (X - C r)) = _
      exact Finset.prod_image (fun i _ j _ h => ht_mono.injective h)
    -- Sign alternation of `Q(t j) = d * P(t j)` gives `s : Fin (d - 2) → ℝ` strictly interlacing `t`.
    have hQ_sign : ∀ j : Fin (d - 1), 0 < (-1 : ℝ) ^ (d - 1 - j.val) * Q.eval (t j) := by
      intro j
      have hQev : Q.eval (t j) = (d : ℝ) * P.eval (t j) := by
        simp only [Q, polarDeriv, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, ht_roots j, mul_zero, sub_zero]
      rw [hQev, hP_fac, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      let Ilo := (Finset.univ : Finset (Fin d)).filter (fun i => i.val ≤ j.val)
      let Ihi := (Finset.univ : Finset (Fin d)).filter (fun i => j.val < i.val)
      have hunion : (Finset.univ : Finset (Fin d)) = Ilo ∪ Ihi := by
        ext i; simp only [Ilo, Ihi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (true_iff _).mpr (le_or_gt i.val j.val)
      have hdisj : Disjoint Ilo Ihi := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact absurd (Finset.mem_filter.mp h2).2 (not_lt.mpr (Finset.mem_filter.mp h1).2)
      have hIhi_card : Ihi.card = d - 1 - j.val := by
        have hbij : Ihi.card = (Finset.Ioo j.val d).card := by
          refine Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
            (fun i₁ _ i₂ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, (Finset.mem_Ioo.mp hm).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ioo.mp hm).1⟩, rfl⟩)
        rw [hbij, Nat.card_Ioo]; omega
      rw [hunion, Finset.prod_union hdisj, ← hIhi_card,
        show (-1 : ℝ) ^ Ihi.card = ∏ _i ∈ Ihi, (-1 : ℝ) by simp]
      have hrearr : (∏ _i ∈ Ihi, (-1 : ℝ)) * ((d : ℝ) * ((∏ i ∈ Ilo, (t j - u i)) * (∏ i ∈ Ihi, (t j - u i)))) =
          (d : ℝ) * (∏ i ∈ Ilo, (t j - u i)) * (∏ i ∈ Ihi, -(t j - u i)) := by
        have hneg : (∏ _i ∈ Ihi, (-1 : ℝ)) * (∏ i ∈ Ihi, (t j - u i)) = ∏ i ∈ Ihi, -(t j - u i) := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring
        rw [← hneg]; ring
      rw [hrearr]
      have hbet := ht_between j ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ rfl rfl
      refine mul_pos (mul_pos (by positivity) (Finset.prod_pos fun i hi => ?_)) (Finset.prod_pos fun i hi => ?_)
      · have hle : i ≤ (⟨j.val, by omega⟩ : Fin d) := by simp [Fin.le_def]; exact (Finset.mem_filter.mp hi).2
        linarith [hu_mono.monotone hle, hbet.1]
      · have hle : (⟨j.val + 1, by omega⟩ : Fin d) ≤ i := by
          simp [Fin.le_def]; exact (Finset.mem_filter.mp hi).2
        linarith [hu_mono.monotone hle, hbet.2]
    have hex_s : ∀ j : Fin (d - 2),
        ∃ c ∈ Set.Ioo (t ⟨j.val, by omega⟩) (t ⟨j.val + 1, by omega⟩), Q.eval c = 0 := by
      intro j
      have h1 := hQ_sign ⟨j.val, by omega⟩
      have h2 := hQ_sign ⟨j.val + 1, by omega⟩
      have hpow : (-1 : ℝ) ^ (d - 1 - j.val) * (-1 : ℝ) ^ (d - 1 - (j.val + 1)) = -1 := by
        rw [← pow_add, show d - 1 - j.val + (d - 1 - (j.val + 1)) = 2 * (d - 2 - j.val) + 1 by omega,
          pow_add, pow_mul]; norm_num
      have hneg : Q.eval (t ⟨j.val, by omega⟩) * Q.eval (t ⟨j.val + 1, by omega⟩) < 0 := by
        have hprod := mul_pos h1 h2
        have heq : ((-1 : ℝ) ^ (d - 1 - j.val) * Q.eval (t ⟨j.val, by omega⟩)) *
            ((-1 : ℝ) ^ (d - 1 - (j.val + 1)) * Q.eval (t ⟨j.val + 1, by omega⟩)) =
            -(Q.eval (t ⟨j.val, by omega⟩) * Q.eval (t ⟨j.val + 1, by omega⟩)) := by
          calc _ = ((-1 : ℝ) ^ (d - 1 - j.val) * (-1 : ℝ) ^ (d - 1 - (j.val + 1))) *
                (Q.eval (t ⟨j.val, by omega⟩) * Q.eval (t ⟨j.val + 1, by omega⟩)) := by ring
            _ = _ := by rw [hpow]; ring
        linarith
      exact exists_root_Ioo_of_mul_neg (ht_mono (show (⟨j.val, by omega⟩ : Fin (d - 1)) < ⟨j.val + 1, by omega⟩ by
        simp [Fin.lt_def])) hneg
    choose s hs_mem hs_roots using hex_s
    have hs_mono : StrictMono s := fun i j hij => by
      have h1 := (hs_mem i).2
      have h2 := (hs_mem j).1
      have hle : (⟨i.val + 1, by omega⟩ : Fin (d - 1)) ≤ ⟨j.val, by omega⟩ := by
        simp [Fin.le_def]; exact hij
      exact lt_of_le_of_lt (le_trans h1.le (ht_mono.monotone hle)) h2
    have hinter : ∀ (j : Fin (d - 2)) (j1 j2 : Fin (d - 1)),
        j1.val = j.val → j2.val = j.val + 1 → t j1 < s j ∧ s j < t j2 := by
      intro j j1 j2 hj1 hj2
      have h1 : t j1 = t ⟨j.val, by omega⟩ := congrArg t (Fin.ext hj1)
      have h2 : t j2 = t ⟨j.val + 1, by omega⟩ := congrArg t (Fin.ext hj2)
      rw [h1, h2]; exact hs_mem j
    let Ss : Finset ℝ := Finset.univ.image s
    have hSs_card : Ss.card = d - 2 := by
      rw [Finset.card_image_of_injective _ hs_mono.injective, Finset.card_fin]
    have hSs_sub : Ss ⊆ Q.roots.toFinset := by
      intro r hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (hs_roots j))
    have h1q : d - 2 ≤ Q.roots.toFinset.card := hSs_card ▸ Finset.card_le_card hSs_sub
    have h2q : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
    have h3q : Q.roots.card ≤ d - 2 := hQ_deg ▸ Polynomial.card_roots' _
    have hQ_R : IsRealRooted Q := isRealRooted_iff_card_roots.mpr (by omega)
    have hQ_nd : Q.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
    have hSs_eq : Ss = Q.roots.toFinset := Finset.eq_of_subset_of_card_le hSs_sub (by omega)
    have hnegQ_fac : -Q = C (-(Q.coeff (d - 2))) * ∏ j : Fin (d - 2), (X - C (s j)) := by
      have hQ_fac : Q = C (Q.coeff (d - 2)) * ∏ j : Fin (d - 2), (X - C (s j)) := by
        have hsplit := isRealRooted_eq_C_mul_prod_roots hQ_R
        have hlc : Q.leadingCoeff = Q.coeff (d - 2) := by rw [Polynomial.leadingCoeff, hQ_deg]
        rw [hlc] at hsplit
        have hroots_eq : Q.roots = Ss.val := by
          rw [hSs_eq, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hQ_nd]
        conv_lhs => rw [hsplit, hroots_eq]
        congr 1
        change (∏ r ∈ Finset.univ.image s, (X - C r)) = _
        exact Finset.prod_image (fun i _ j _ h => hs_mono.injective h)
      conv_lhs => rw [hQ_fac]
      rw [map_neg, neg_mul]
    have hpsd : (bezoutianMatrix (d - 1) P.derivative (-Q)).PosSemidef := by
      have hm1 : 1 ≤ d - 1 := by omega
      let s' : Fin (d - 1 - 1) → ℝ := fun j => s ⟨j.val, by omega⟩
      have hs'_mono : StrictMono s' := fun i j hij => hs_mono (show (⟨i.val, by omega⟩ : Fin (d - 2)) < ⟨j.val, by omega⟩ from hij)
      have hnegQ_fac' : -Q = C (-(Q.coeff (d - 2))) * ∏ j : Fin (d - 1 - 1), (X - C (s' j)) := by
        conv_lhs => rw [hnegQ_fac]
        congr 1
      exact bezoutian_posSemidef_of_interlacing hm1 P.derivative (-Q) (d : ℝ) (-(Q.coeff (d - 2)))
        (by positivity) (by linarith) t ht_mono s' hs'_mono
        (fun j j1 j2 hj1 hj2 => hinter ⟨j.val, by omega⟩ j1 j2 hj1 hj2) hP'_fac hnegQ_fac'
    exact ⟨⟨TgOp_deriv_identity hd g (rootPoly x), hQ_eq, hP'_deg, hP'_R, hP'_nd,
      hQ_deg, hQ_R, hQ_nd, t, s, ht_mono, ht_roots, hs_mono, hs_roots, hinter⟩, hpsd⟩
  -- Assemble both parts of Theorem 1.3!
  refine ⟨hpart1, fun x hx_sum hx_ne => ?_⟩
  set P := TgOp d d g (rootPoly x)
  set Q := polarDeriv d P
  set M := bezoutianMatrix (d - 1) P.derivative (-Q)
  -- PSD for arbitrary `x ∈ H_0 \ {0}` by continuity from injective `x_k → x`.
  have hM_psd : M.PosSemidef := by
    obtain ⟨xk, hxk_sum, hxk_ne, hxk_inj, hxk_lim⟩ := exists_injective_zeroSum_approx hd x hx_sum hx_ne
    let Pk : ℕ → Polynomial ℝ := fun k => TgOp d d g (rootPoly (xk k))
    let Qk : ℕ → Polynomial ℝ := fun k => polarDeriv d (Pk k)
    let Mk : ℕ → Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := fun k => bezoutianMatrix (d - 1) (Pk k).derivative (-Qk k)
    have hMk_psd : ∀ k, (Mk k).PosSemidef := fun k => (hinj_core (xk k) (hxk_sum k) (hxk_ne k) (hxk_inj k)).2
    have hPk_lim : ∀ m : ℕ, Tendsto (fun k => (Pk k).coeff m) atTop (𝓝 (P.coeff m)) := fun m => by
      dsimp only [Pk, P]
      simp_rw [TgOp_coeff]
      split_ifs
      · exact tendsto_const_nhds
      · unfold normCoeff
        exact ((tendsto_const_nhds.mul
          (((continuous_rootPoly_coeff (d - (d - m))).continuousAt.tendsto.comp hxk_lim).div_const _)).div_const _)
      · exact tendsto_const_nhds
    have hP'k_lim : ∀ m : ℕ, Tendsto (fun k => (Pk k).derivative.coeff m) atTop (𝓝 (P.derivative.coeff m)) := fun m => by
      simp_rw [Polynomial.coeff_derivative]
      exact (hPk_lim (m + 1)).mul tendsto_const_nhds
    have hnegQk_lim : ∀ m : ℕ, Tendsto (fun k => (-Qk k).coeff m) atTop (𝓝 ((-Q).coeff m)) := fun m => by
      simp_rw [Polynomial.coeff_neg, Qk, Q, polarDeriv_coeff]
      exact (tendsto_const_nhds.mul (hPk_lim m)).neg
    have hMk_lim : ∀ i j : Fin (d - 1), Tendsto (fun k => Mk k i j) atTop (𝓝 (M i j)) := fun i j => by
      simp only [Mk, M, bezoutianMatrix, Matrix.of_apply]
      exact tendsto_finsetSum _ fun r _ =>
        ((hP'k_lim (i.val + j.val + 1 - r)).mul (hnegQk_lim r)).sub
          ((hP'k_lim r).mul (hnegQk_lim (i.val + j.val + 1 - r)))
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial]
      have hsym : ∀ k, Mk k j i = Mk k i j := fun k => by
        have hH := (hMk_psd k).1
        have := congrArg (fun N => N i j) hH
        simpa [Matrix.conjTranspose_apply, star_trivial] using this
      exact tendsto_nhds_unique (hMk_lim j i) ((hMk_lim i j).congr fun k => (hsym k).symm)
    · intro u
      have hquad_lim : Tendsto (fun k => star u ⬝ᵥ (Mk k).mulVec u) atTop (𝓝 (star u ⬝ᵥ M.mulVec u)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
        refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
        exact tendsto_finsetSum _ fun j _ => (hMk_lim i j).mul tendsto_const_nhds
      exact ge_of_tendsto' hquad_lim fun k => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hMk_psd k)).2 u
  -- Bézoutian evaluation & diagonal `mixedDerivOne` identity!
  have ⟨hbez_ne, hbez_diag⟩ := bezoutian_diag_eq hd P (hP_monic_deg x).2.le
  refine ⟨hsimple x hx_sum hx_ne, hmult0 x hx_sum hx_ne,
    fun hx_inj => (hinj_core x hx_sum hx_ne hx_inj).1, hM_psd, hbez_ne, fun t => ?_⟩
  -- Relate `eval (x - t 1) (mixedDerivOne p_g)` to `P'(t)^2 - P(t) P''(t)`.
  have hslice := hookPolyPg_slice_eq_TgOp (by omega) le_rfl g x hx_sum
  have hP_eval : P.eval t = (-1 : ℝ) ^ d * MvPolynomial.eval (fun i => x i - t) (hookPolyPg d d g) := by
    rw [show P = TgOp d d g (rootPoly x) from rfl, ← hslice, Polynomial.eval_mul, Polynomial.eval_C,
      slicePoly_eval]
    congr 1; exact congrArg (fun v => MvPolynomial.eval v (hookPolyPg d d g)) (funext fun i => by ring)
  have hP'_eval : P.derivative.eval t =
      -((-1 : ℝ) ^ d) * MvPolynomial.eval (fun i => x i - t) (dirDerivOne (hookPolyPg d d g)) := by
    rw [show P = TgOp d d g (rootPoly x) from rfl, ← hslice, Polynomial.derivative_C_mul,
      slicePoly_neg_one_deriv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_neg,
      slicePoly_eval]
    have harg : (fun i => x i + (-1 : ℝ) * t) = (fun i => x i - t) := funext fun i => by ring
    rw [harg]; ring
  have hP''_eval : P.derivative.derivative.eval t =
      (-1 : ℝ) ^ d * MvPolynomial.eval (fun i => x i - t) (dirDerivOne (dirDerivOne (hookPolyPg d d g))) := by
    rw [show P = TgOp d d g (rootPoly x) from rfl, ← hslice, Polynomial.derivative_C_mul,
      slicePoly_neg_one_deriv, Polynomial.derivative_C_mul, Polynomial.derivative_neg,
      slicePoly_neg_one_deriv, neg_neg, Polynomial.eval_mul, Polynomial.eval_C, slicePoly_eval]
    have harg : (fun i => x i + (-1 : ℝ) * t) = (fun i => x i - t) := funext fun i => by ring
    rw [harg]
  have hmix_eq : MvPolynomial.eval (fun i => x i - t) (mixedDerivOne (hookPolyPg d d g)) =
      (P.derivative.eval t) ^ 2 - P.eval t * P.derivative.derivative.eval t := by
    unfold mixedDerivOne
    rw [map_sub, map_pow, map_mul, hP_eval, hP'_eval, hP''_eval]
    have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
    set a0 := MvPolynomial.eval (fun i => x i - t) (hookPolyPg d d g)
    set a1 := MvPolynomial.eval (fun i => x i - t) (dirDerivOne (hookPolyPg d d g))
    set a2 := MvPolynomial.eval (fun i => x i - t) (dirDerivOne (dirDerivOne (hookPolyPg d d g)))
    calc a1 ^ 2 - a0 * a2
        = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * (a1 ^ 2 - a0 * a2) := by rw [hsq, one_mul]
      _ = (-((-1 : ℝ) ^ d) * a1) ^ 2 - ((-1 : ℝ) ^ d * a0) * ((-1 : ℝ) ^ d * a2) := by ring
  have hdiag_t := hbez_diag t
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hident : MvPolynomial.eval (fun i => x i - t) (mixedDerivOne (hookPolyPg d d g)) =
      (1 / (d : ℝ)) * (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), M i j * t ^ i.val * t ^ j.val) +
      (1 / (d : ℝ)) * (P.derivative.eval t) ^ 2 := by
    rw [hmix_eq, hdiag_t]
    field_simp [hd0]; ring
  refine ⟨hident, ?_⟩
  rw [hident]
  have hB_nn : 0 ≤ ∑ i : Fin (d - 1), ∑ j : Fin (d - 1), M i j * t ^ i.val * t ^ j.val := by
    let u : Fin (d - 1) → ℝ := fun i => t ^ i.val
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_psd).2 u
    have hrew : star u ⬝ᵥ M.mulVec u =
        ∑ i : Fin (d - 1), ∑ j : Fin (d - 1), M i j * t ^ i.val * t ^ j.val := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, u]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rwa [hrew] at hquad
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  exact add_nonneg (mul_nonneg (div_nonneg zero_le_one hd_pos.le) hB_nn)
    (mul_nonneg (div_nonneg zero_le_one hd_pos.le) (sq_nonneg _))

/-- Theorem 1.4: Non-diagonal non-extendability for all `d ≥ 5`. -/
theorem proof_thm_1_4_nonext
    {d : ℕ} (hd : 5 ≤ d) :
    InHPlus d (gNonExt d) ∧
    IsZeroSumPreserver d d (TgOp d d (gNonExt d)) ∧
    ¬ ∃ T' : polyLe d →ₗ[ℝ] polyLe d,
      (∀ f : polyLe d, IsRealRooted f.1 → IsRealRooted (T' f).1) ∧
      (∀ f : polyLe d, f.1 ∈ polyZeroSum d → (T' f).1 = TgOp d d (gNonExt d) f.1) := by
  obtain ⟨hInH, hNoExt⟩ := proof_thm_1_4_nonext_core hd
  exact ⟨hInH, preserver_of_inHPlus (by omega) (gNonExt d) hInH, hNoExt⟩

end BLS082

end
