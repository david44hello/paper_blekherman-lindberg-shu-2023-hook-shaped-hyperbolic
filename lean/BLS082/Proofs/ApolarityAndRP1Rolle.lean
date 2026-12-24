/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BLS082.Defs.Hyperbolic
public import BLS082.Proofs.ClassicalTools
public import BLS082.Proofs.ElementaryAndSzego
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Projection

/-!
# Hyperbolic Singularity, Universal Apolarity, and `ℝℙ^1` Möbius–Rolle Elimination (Lane A)

Proofs of Lemma 3.1, Proposition 3.2, and Proposition 3.3, together with the algebraic
correspondence between `hookPolyPg` and `TgOp`.
-/

public section

namespace BLS082

open Polynomial Filter Topology

/-! ### Section 1: Homogeneous Slice Polynomials, Partial Derivatives, and Lemma 3.1 -/

private lemma coeff_mul_add_of_natDegree_le {p q : Polynomial ℝ} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro ⟨x, y⟩ hxy hne
    have hsum : x + y = a + b := Finset.mem_antidiagonal.mp hxy
    by_cases h1 : a < x
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : b < y := by
        have hne' : ¬ (x = a ∧ y = b) := fun ⟨hx, hy⟩ => hne (by subst hx hy; rfl)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) h

lemma slicePoly_natDegree_le {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ d) (y v : Fin n → ℝ) :
    (slicePoly p y v).natDegree ≤ d := by
  have hp_hom : p.IsHomogeneous d := hp
  unfold slicePoly
  rw [p.as_sum, map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun s hs => ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.mem_support_iff] at hs
  have hdeg_s : ∑ j ∈ s.support, s j = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp_hom hs
  rw [MvPolynomial.aeval_monomial]
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add, Finsupp.prod]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun j _ => Polynomial.natDegree_pow_le) ?_
  calc ∑ j ∈ s.support, s j * (C (y j) + C (v j) * X).natDegree
      ≤ ∑ j ∈ s.support, s j * 1 := by
        refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
    _ = d := by simpa using hdeg_s

lemma slicePoly_coeff_top {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ d) (y v : Fin n → ℝ) :
    (slicePoly p y v).coeff d = MvPolynomial.eval v p := by
  have hp_hom : p.IsHomogeneous d := hp
  unfold slicePoly
  rw [p.as_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [MvPolynomial.mem_support_iff] at hs
  have hdeg_s : ∑ j ∈ s.support, s j = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp_hom hs
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Polynomial.algebraMap_eq,
    Polynomial.coeff_C_mul]
  congr 1
  have hprod_coeff : ∀ (t : Finset (Fin n)),
      (∏ j ∈ t, (C (y j) + C (v j) * X) ^ s j).natDegree ≤ ∑ j ∈ t, s j ∧
      (∏ j ∈ t, (C (y j) + C (v j) * X) ^ s j).coeff (∑ j ∈ t, s j) = ∏ j ∈ t, (v j) ^ s j := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      have hlin_deg : (C (y a) + C (v a) * X : Polynomial ℝ).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
      have hpow_deg : ((C (y a) + C (v a) * X : Polynomial ℝ) ^ s a).natDegree ≤ s a :=
        le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left (s a) hlin_deg)
      have hpow_coeff : ((C (y a) + C (v a) * X : Polynomial ℝ) ^ s a).coeff (s a) = v a ^ s a := by
        induction s a with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, pow_succ]
          have h1 : ((C (y a) + C (v a) * X : Polynomial ℝ) ^ m).natDegree ≤ m :=
            le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left m hlin_deg)
          rw [coeff_mul_add_of_natDegree_le h1 hlin_deg, ihm]
          simp
      refine ⟨le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hpow_deg ih.1), ?_⟩
      rw [coeff_mul_add_of_natDegree_le hpow_deg ih.1, hpow_coeff, ih.2]
  have h1 := (hprod_coeff s.support).2
  rw [hdeg_s] at h1
  exact h1

lemma slicePoly_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (y v : Fin n → ℝ) (t : ℝ) :
    (slicePoly p y v).eval t = MvPolynomial.eval (fun j => y j + v j * t) p := by
  unfold slicePoly
  change (Polynomial.evalRingHom t) ((MvPolynomial.aeval (fun j => C (y j) + C (v j) * X)) p) = _
  have hcomp :
      (Polynomial.evalRingHom t).comp
        (MvPolynomial.aeval (fun j => C (y j) + C (v j) * X)).toRingHom =
      MvPolynomial.eval (fun j => y j + v j * t) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro j; simp
  exact congrArg (fun f => f p) hcomp

lemma slicePoly_pderiv_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (y v : Fin n → ℝ) :
    (slicePoly p y v).derivative =
      ∑ i : Fin n, C (v i) * slicePoly (MvPolynomial.pderiv i p) y v := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [slicePoly]
  | add p q hp hq =>
    have hadd : slicePoly (p + q) y v = slicePoly p y v + slicePoly q y v := map_add _ _ _
    rw [hadd, Polynomial.derivative_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : slicePoly (MvPolynomial.pderiv i (p + q)) y v =
        slicePoly (MvPolynomial.pderiv i p) y v + slicePoly (MvPolynomial.pderiv i q) y v := by
      rw [map_add]; exact map_add _ _ _
    rw [hi, mul_add]
  | mul_X p j hp =>
    have hmul : slicePoly (p * MvPolynomial.X j) y v =
        slicePoly p y v * (C (y j) + C (v j) * X) := by
      simp [slicePoly]
    rw [hmul, Polynomial.derivative_mul, hp]
    have hdx : (C (y j) + C (v j) * X : Polynomial ℝ).derivative = C (v j) := by
      simp
    rw [hdx]
    have hpderiv : ∀ i : Fin n,
        slicePoly (MvPolynomial.pderiv i (p * MvPolynomial.X j)) y v =
          slicePoly (MvPolynomial.pderiv i p) y v * (C (y j) + C (v j) * X) +
          (if i = j then slicePoly p y v else 0) := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one]
        have h1 : slicePoly (p + MvPolynomial.X i * MvPolynomial.pderiv i p) y v =
            slicePoly p y v + slicePoly (MvPolynomial.X i) y v * slicePoly (MvPolynomial.pderiv i p) y v := by
          unfold slicePoly; rw [map_add, map_mul]
        rw [h1]
        have hx : slicePoly (MvPolynomial.X i) y v = C (y i) + C (v i) * X := by simp [slicePoly]
        rw [hx]; ring
      · have hji : ¬ (j = i) := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, mul_zero, zero_add, add_zero]
        have h1 : slicePoly (MvPolynomial.X j * MvPolynomial.pderiv i p) y v =
            slicePoly (MvPolynomial.X j) y v * slicePoly (MvPolynomial.pderiv i p) y v := by
          unfold slicePoly; rw [map_mul]
        rw [h1]
        have hx : slicePoly (MvPolynomial.X j) y v = C (y j) + C (v j) * X := by simp [slicePoly]
        rw [hx]; ring
    have hsum_eq :
        ∑ i : Fin n, C (v i) * slicePoly (MvPolynomial.pderiv i (p * MvPolynomial.X j)) y v =
        (∑ i : Fin n, C (v i) * (slicePoly (MvPolynomial.pderiv i p) y v * (C (y j) + C (v j) * X))) +
        (∑ i : Fin n, C (v i) * (if i = j then slicePoly p y v else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hpderiv i, mul_add]
    rw [hsum_eq]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij; simp [hij]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem

lemma slicePoly_single_deriv_eval_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ)
    (i : Fin n) :
    (slicePoly p y (Pi.single i 1)).derivative.eval 0 =
      MvPolynomial.eval y (MvPolynomial.pderiv i p) := by
  rw [slicePoly_pderiv_eval, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single i]
  · simp [slicePoly_eval]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

lemma slicePoly_dirDerivOne {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) :
    (slicePoly p y (fun _ => 1)).derivative = slicePoly (dirDerivOne p) y (fun _ => 1) := by
  rw [slicePoly_pderiv_eval]
  simp [dirDerivOne, slicePoly, map_sum]

/-- Lemma 3.1: Hyperbolic singularity — a multiple root along `1` forces `∇p(y*) = 0`. -/
theorem proof_lem_3_1_hyp_sing
    {d : ℕ} (hd : 1 ≤ d)
    (p : MvPolynomial (Fin d) ℝ)
    (hp_hom : p ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ d)
    (hp_hyp : IsHyperbolic p (fun _ => 1))
    (y : Fin d → ℝ)
    (h0 : (slicePoly p y (fun _ => 1)).eval 0 = 0)
    (h1 : (slicePoly p y (fun _ => 1)).derivative.eval 0 = 0) :
    ∀ i : Fin d, MvPolynomial.eval y (MvPolynomial.pderiv i p) = 0 := by
  intro i
  by_contra hb
  set b : ℝ := MvPolynomial.eval y (MvPolynomial.pderiv i p)
  set f : Polynomial ℝ := slicePoly p y (fun _ => 1)
  have hf_deg : f.natDegree ≤ d := slicePoly_natDegree_le hp_hom y (fun _ => 1)
  have hf_top : f.coeff d ≠ 0 := by
    rw [slicePoly_coeff_top hp_hom y (fun _ => 1)]
    exact hp_hyp.1
  have hex : ∃ k, f.coeff k ≠ 0 := ⟨d, hf_top⟩
  classical
  set m : ℕ := Nat.find hex
  have hm_ne : f.coeff m ≠ 0 := Nat.find_spec hex
  have hm_min : ∀ k < m, f.coeff k = 0 := fun k hk => of_not_not (Nat.find_min hex hk)
  have hm_le_d : m ≤ d := Nat.find_min' hex hf_top
  have hf0 : f.coeff 0 = 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero] at h0
  have hf1 : f.coeff 1 = 0 := by
    have h' := h1
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at h'
    simpa using h'
  have hm_ge_2 : 2 ≤ m := by
    by_contra hlt
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with h | h
    · rw [h] at hm_ne; exact hm_ne hf0
    · rw [h] at hm_ne; exact hm_ne hf1
  set a : ℝ := f.coeff m
  -- Build the bivariate polynomial Φ(q) ∈ (Polynomial ℝ)[E] expanding q(y + t*1 + E*e_i) in E.
  let Φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial (Polynomial ℝ) :=
    MvPolynomial.aeval (fun j : Fin d =>
      Polynomial.C (Polynomial.C (y j) + Polynomial.X) +
      if j = i then Polynomial.X else 0)
  have hΦ_eval : ∀ (q : MvPolynomial (Fin d) ℝ) (ε : ℝ),
      (Φ q).eval (Polynomial.C ε) =
        slicePoly q (fun j => y j + ε * Pi.single (M := fun _ => ℝ) i (1 : ℝ) j) (fun _ => 1) := by
    intro q ε
    have hcomp :
        ((Polynomial.evalRingHom (Polynomial.C ε)).comp Φ.toRingHom) =
        (MvPolynomial.aeval (fun j : Fin d =>
          Polynomial.C (y j + ε * Pi.single (M := fun _ => ℝ) i (1 : ℝ) j) +
            Polynomial.C 1 * Polynomial.X)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [Φ]
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Φ,
          MvPolynomial.aeval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
          Polynomial.eval_C]
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceIte, Polynomial.eval_X, Pi.single_eq_same, mul_one, map_add, map_one,
            one_mul]
          ring
        · simp [hj]
    exact congrArg (fun h => h q) hcomp
  have hΦ_c0 : ∀ q : MvPolynomial (Fin d) ℝ,
      (Φ q).coeff 0 = slicePoly q y (fun _ => 1) := by
    intro q
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have h := hΦ_eval q 0
    simp only [map_zero, zero_mul, add_zero] at h
    exact h
  have hΦ_c1 : ∀ q : MvPolynomial (Fin d) ℝ,
      (Φ q).coeff 1 = slicePoly (MvPolynomial.pderiv i q) y (fun _ => 1) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [Φ, slicePoly]
    | add q₁ q₂ h1 h2 => simp [map_add, Polynomial.coeff_add, h1, h2, slicePoly]
    | mul_X q j hq =>
      have hmul : Φ (q * MvPolynomial.X j) =
          Φ q * (Polynomial.C (Polynomial.C (y j) + Polynomial.X) +
            if j = i then Polynomial.X else 0) := by
        simp [Φ]
      have hant1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      rw [hmul, Polynomial.coeff_mul, hant1, Finset.sum_pair (by decide), hΦ_c0, hq]
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, Polynomial.coeff_add, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_zero, add_zero, Polynomial.coeff_C_succ, Polynomial.coeff_X_one,
          zero_add, mul_one, slicePoly, map_add, map_mul, MvPolynomial.aeval_X, map_one, one_mul]
        ring
      · have hij : i ≠ j := Ne.symm hji
        simp only [hji, ↓reduceIte, add_zero, Polynomial.coeff_C_zero,
          Polynomial.coeff_C_succ, mul_zero, zero_add]
        have h1 : slicePoly (MvPolynomial.X j * MvPolynomial.pderiv i q) y (fun _ => 1) =
            (C (y j) + X) * slicePoly (MvPolynomial.pderiv i q) y (fun _ => 1) := by
          unfold slicePoly; rw [map_mul, MvPolynomial.aeval_X]; simp
        rw [h1]; ring
  have hΦ_deg : ∀ {k : ℕ} {q : MvPolynomial (Fin d) ℝ},
      q ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ k →
      (Φ q).natDegree ≤ k ∧ ∀ r, ((Φ q).coeff r).natDegree ≤ k := by
    intro k q hq
    have hq_hom : q.IsHomogeneous k := hq
    rw [q.as_sum, map_sum]
    have hterm : ∀ s ∈ q.support,
        (Φ (MvPolynomial.monomial s (q.coeff s))).natDegree ≤ k ∧
        ∀ r, ((Φ (MvPolynomial.monomial s (q.coeff s))).coeff r).natDegree ≤ k := by
      intro s hs
      have hdeg_s : ∑ j ∈ s.support, s j = k := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hq_hom (MvPolynomial.mem_support_iff.mp hs)
      rw [MvPolynomial.aeval_monomial, Finsupp.prod]
      have hprod_bound : ∀ (t : Finset (Fin d)),
          (∏ j ∈ t, (Polynomial.C (Polynomial.C (y j) + Polynomial.X) +
            if j = i then Polynomial.X else 0) ^ s j).natDegree ≤ ∑ j ∈ t, s j ∧
          ∀ r, ((∏ j ∈ t, (Polynomial.C (Polynomial.C (y j) + Polynomial.X) +
            if j = i then Polynomial.X else 0) ^ s j).coeff r).natDegree ≤ ∑ j ∈ t, s j := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          refine ⟨by simp, fun r => ?_⟩
          simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
          split_ifs <;> simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have hlin : ∀ e : ℕ,
              ((Polynomial.C (Polynomial.C (y a) + Polynomial.X) +
                if a = i then Polynomial.X else 0) ^ e).natDegree ≤ e ∧
              ∀ r, (((Polynomial.C (Polynomial.C (y a) + Polynomial.X) +
                if a = i then Polynomial.X else 0) ^ e).coeff r).natDegree ≤ e := by
            intro e
            induction e with
            | zero =>
              refine ⟨by simp, fun r => ?_⟩
              simp only [pow_zero, Polynomial.coeff_one]
              split_ifs <;> simp
            | succ e ihe =>
              rw [pow_succ]
              set F := (Polynomial.C (Polynomial.C (y a) + Polynomial.X) +
                if a = i then Polynomial.X else 0)
              have hFdeg : F.natDegree ≤ 1 := by
                refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
                split_ifs <;> simp
              have hFc : ∀ u, (F.coeff u).natDegree ≤ 1 := by
                intro u
                simp only [F, Polynomial.coeff_add]
                refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
                · rcases u with _ | u
                  · simp only [Polynomial.coeff_C_zero]
                    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
                  · simp
                · split_ifs
                  · rw [Polynomial.coeff_X]; split_ifs <;> simp
                  · simp
              refine ⟨le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ihe.1 hFdeg), fun r => ?_⟩
              rw [Polynomial.coeff_mul]
              refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun pq _ => ?_)
              exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (ihe.2 pq.1) (hFc pq.2))
          have ha_b := hlin (s a)
          refine ⟨le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ha_b.1 ih.1), fun r => ?_⟩
          rw [Polynomial.coeff_mul]
          refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun pq _ => ?_)
          exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (ha_b.2 pq.1) (ih.2 pq.2))
      have hpb := hprod_bound s.support
      rw [hdeg_s] at hpb
      have halg : (algebraMap ℝ (Polynomial (Polynomial ℝ))) (q.coeff s) =
          Polynomial.C (Polynomial.C (q.coeff s)) := rfl
      rw [halg]
      refine ⟨le_trans Polynomial.natDegree_mul_le ?_, fun r => ?_⟩
      · rw [Polynomial.natDegree_C, zero_add]; exact hpb.1
      · rw [Polynomial.coeff_C_mul]
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]; exact hpb.2 r
    refine ⟨le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun s hs => (hterm s hs).1),
      fun r => ?_⟩
    rw [Polynomial.finsetSum_coeff]
    exact le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun s hs => (hterm s hs).2 r)
  have hΦp_deg := hΦ_deg hp_hom
  -- Choose sign σ ∈ {1, -1} so that a * (σ * b) > 0.
  let σ : ℝ := if 0 < a * b then 1 else -1
  have hσ_ne : σ ≠ 0 := by simp only [σ]; split_ifs <;> norm_num
  have hσ_pos : 0 < a * (σ * b) := by
    simp only [σ]
    split_ifs with hab
    · linarith
    · have hne : a * b ≠ 0 := mul_ne_zero hm_ne hb
      have hlt : a * b < 0 := lt_of_le_of_ne (not_lt.mp hab) hne
      linarith
  -- Construct rescaled real-rooted polynomials P_n(u) converging to C a * X^m + C (σ * b).
  let δ : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n, 0 < δ n := fun n => inv_pos.mpr (by positivity)
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Pn : ℕ → Polynomial ℝ := fun n =>
    C ((δ n ^ m)⁻¹) *
      (slicePoly p (fun j => y j + (σ * δ n ^ m) * Pi.single (M := fun _ => ℝ) i (1 : ℝ) j) (fun _ => 1)).comp
        (C (δ n) * X)
  have hPn_deg : ∀ n, (Pn n).natDegree ≤ d := by
    intro n
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hlin : (C (δ n) * X : Polynomial ℝ).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp)
    calc (slicePoly p (fun j => y j + (σ * δ n ^ m) * Pi.single (M := fun _ => ℝ) i (1 : ℝ) j)
            (fun _ => 1)).natDegree * (C (δ n) * X : Polynomial ℝ).natDegree
        ≤ d * 1 := Nat.mul_le_mul (slicePoly_natDegree_le hp_hom _ _) hlin
      _ = d := mul_one d
  have hPn_real : ∀ n, IsRealRooted (Pn n) := by
    intro n
    refine isRealRooted_mul (isRealRooted_C _) ?_
    have hcomp := (isRealRooted_comp_linear (p := slicePoly p
      (fun j => y j + (σ * δ n ^ m) * Pi.single (M := fun _ => ℝ) i (1 : ℝ) j) (fun _ => 1))
      (a := δ n) (b := 0) (hδ_pos n).ne').mpr (hp_hyp.2 _)
    simpa using hcomp
  let L : Polynomial ℝ := C a * X ^ m + C (σ * b)
  have hL_deg : L.natDegree ≤ d := by
    have h1 : (C a * X ^ m : Polynomial ℝ).natDegree ≤ d :=
      le_trans Polynomial.natDegree_mul_le (by simp [hm_le_d])
    have h2 : (C (σ * b) : Polynomial ℝ).natDegree ≤ d := by
      rw [Polynomial.natDegree_C]; exact Nat.zero_le d
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)
  have hPn_coeff : ∀ (n k : ℕ), (Pn n).coeff k =
      ∑ r ∈ Finset.range (d + 1),
        (σ ^ r * ((Φ p).coeff r).coeff k) * ((δ n ^ m)⁻¹ * (δ n ^ m) ^ r * δ n ^ k) := by
    intro n k
    have hq_eq : slicePoly p (fun j => y j + (σ * δ n ^ m) * Pi.single (M := fun _ => ℝ) i (1 : ℝ) j)
        (fun _ => 1) =
        ∑ r ∈ Finset.range (d + 1), C ((σ * δ n ^ m) ^ r) * (Φ p).coeff r := by
      rw [← hΦ_eval p (σ * δ n ^ m),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hΦp_deg.1)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← map_pow, mul_comm]
    have hcomp_coeff : ∀ (q : Polynomial ℝ) (c : ℝ),
        (q.comp (C c * X)).coeff k = q.coeff k * c ^ k := by
      intro q c
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
      rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k < q.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · exact ite_eq_left rfl
        · intro j _ hjk; exact ite_eq_right (Ne.symm hjk)
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        · intro j hj; have := Finset.mem_range.mp hj; exact ite_eq_right (by omega)
    simp only [Pn, Polynomial.coeff_C_mul, hcomp_coeff, hq_eq, Polynomial.finsetSum_coeff,
      Finset.mul_sum, Finset.sum_mul, mul_pow]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hlim : ∀ k ≤ d, Tendsto (fun n => (Pn n).coeff k) atTop (𝓝 (L.coeff k)) := by
    intro k hk
    simp_rw [hPn_coeff _ k]
    have hterm_lim : ∀ r ∈ Finset.range (d + 1),
        Tendsto (fun n => (σ ^ r * ((Φ p).coeff r).coeff k) *
            ((δ n ^ m)⁻¹ * (δ n ^ m) ^ r * δ n ^ k)) atTop
          (𝓝 (if r = 0 ∧ k = m then a else if r = 1 ∧ k = 0 then σ * b else 0)) := by
      intro r _
      rcases r with _ | _ | r'
      · -- r = 0
        have hc0 : ((Φ p).coeff 0).coeff k = f.coeff k := by rw [hΦ_c0]
        rw [hc0]
        rcases lt_trichotomy k m with hlt | rfl | hgt
        · simp only [hlt.ne, and_false, ↓reduceIte, hm_min k hlt, mul_zero, zero_mul]
          exact tendsto_const_nhds
        · simp only [and_self, ↓reduceIte, pow_zero, one_mul, a]
          refine tendsto_const_nhds.congr fun n => ?_
          have hpos : δ n ^ m ≠ 0 := pow_ne_zero _ (hδ_pos n).ne'
          field_simp [hpos]
        · simp only [hgt.ne', and_false, ↓reduceIte, pow_zero, one_mul]
          have h0 : (0 : ℝ) ^ (k - m) = 0 := zero_pow (by omega)
          have hpow := (hδ_lim.pow (k - m)).const_mul (f.coeff k)
          rw [h0, mul_zero] at hpow
          refine hpow.congr fun n => ?_
          have hpos : δ n ^ m ≠ 0 := pow_ne_zero _ (hδ_pos n).ne'
          have hsplit : δ n ^ k = δ n ^ m * δ n ^ (k - m) := by
            rw [← pow_add, Nat.add_sub_of_le hgt.le]
          rw [hsplit]
          field_simp [hpos]
      · -- r = 1
        have hc1 : ((Φ p).coeff 1).coeff k = (slicePoly (MvPolynomial.pderiv i p) y (fun _ => 1)).coeff k := by
          rw [hΦ_c1]
        have hr0 : ¬ ((0 + 1 : ℕ) = 0) := by omega
        have hr1 : (0 + 1 : ℕ) = 1 := rfl
        rw [hr1] at *
        rw [hc1]
        rcases k with _ | k'
        · simp only [Nat.one_ne_zero, false_and, ↓reduceIte, and_self, pow_one, pow_zero, mul_one]
          have hb_eq : (slicePoly (MvPolynomial.pderiv i p) y (fun _ => 1)).coeff 0 = b := by
            rw [Polynomial.coeff_zero_eq_eval_zero]
            simpa [b] using slicePoly_eval (MvPolynomial.pderiv i p) y (fun _ => 1) 0
          rw [hb_eq]
          refine tendsto_const_nhds.congr fun n => ?_
          have hpos : δ n ^ m ≠ 0 := pow_ne_zero _ (hδ_pos n).ne'
          field_simp [hpos]
        · have hk0 : ¬ (k' + 1 = 0) := Nat.succ_ne_zero k'
          simp only [Nat.one_ne_zero, false_and, hk0, and_false, ↓reduceIte, pow_one]
          have h0 : (0 : ℝ) ^ (k' + 1) = 0 := zero_pow (Nat.succ_ne_zero k')
          have hpow := (hδ_lim.pow (k' + 1)).const_mul
            (σ * (slicePoly (MvPolynomial.pderiv i p) y (fun _ => 1)).coeff (k' + 1))
          rw [h0, mul_zero] at hpow
          refine hpow.congr fun n => ?_
          have hpos : δ n ^ m ≠ 0 := pow_ne_zero _ (hδ_pos n).ne'
          field_simp [hpos]
      · -- r ≥ 2
        have hr0 : ¬ (r' + 2 = 0) := by omega
        have hr1 : ¬ (r' + 2 = 1) := by omega
        simp only [hr0, hr1, false_and, ↓reduceIte]
        have hexp : 0 < (r' + 1) * m + k := by nlinarith [hm_ge_2]
        have h0 : (0 : ℝ) ^ ((r' + 1) * m + k) = 0 := zero_pow hexp.ne'
        have hpow := (hδ_lim.pow ((r' + 1) * m + k)).const_mul
          (σ ^ (r' + 2) * ((Φ p).coeff (r' + 2)).coeff k)
        rw [h0, mul_zero] at hpow
        refine hpow.congr fun n => ?_
        have hpos : δ n ^ m ≠ 0 := pow_ne_zero _ (hδ_pos n).ne'
        have hsplit : (δ n ^ m) ^ (r' + 2) * δ n ^ k =
            δ n ^ m * δ n ^ ((r' + 1) * m + k) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1; ring
        rw [mul_assoc ((δ n ^ m)⁻¹), hsplit]
        field_simp [hpos]
    have hsum := tendsto_finsetSum (Finset.range (d + 1)) hterm_lim
    have htarget :
        (∑ r ∈ Finset.range (d + 1),
          if r = 0 ∧ k = m then a else if r = 1 ∧ k = 0 then σ * b else 0) = L.coeff k := by
      have h0mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      have h1mem : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      simp only [L, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
      by_cases hkm : k = m
      · subst hkm
        have hm0 : m ≠ 0 := by omega
        rw [Finset.sum_eq_single 0]
        · simp [hm0]
        · intro r _ hr0; simp [hr0, hm0]
        · intro h; exact absurd h0mem h
      · by_cases hk0 : k = 0
        · subst hk0
          rw [Finset.sum_eq_single 1]
          · simp [show (0 : ℕ) ≠ m by omega]
          · intro r _ hr1; simp [hr1, show (0 : ℕ) ≠ m by omega]
          · intro h; exact absurd h1mem h
        · rw [Finset.sum_eq_zero]
          · simp [hkm, hk0]
          · intro r _; simp [hkm, hk0]
    rwa [htarget] at hsum
  have hL_real : IsRealRooted L := hurwitz_real_rooted_limit hPn_deg hL_deg hPn_real hlim
  exact not_isRealRooted_C_mul_X_pow_add_C hm_ge_2 hm_ne (mul_ne_zero hσ_ne hb)
    (fun _ => hσ_pos) hL_real

/-! ### Section 2: `hookPoly`, `hookPolyPg`, and `TgOp` Master Identities -/

lemma esymm_eval_eq_sum_prod {n k : ℕ} (x : Fin n → ℝ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ k) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i := by
  have hprod : ∀ s : Finset (Fin n),
      (∑ i ∈ s, Finsupp.single i 1).prod (fun i e => x i ^ e) = ∏ i ∈ s, x i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hsing : (Finsupp.single a 1).prod (fun i e => x i ^ e) = x a ^ 1 :=
        Finsupp.prod_single_index (pow_zero (x a))
      rw [Finset.sum_insert ha,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        hsing, pow_one, ih, Finset.prod_insert ha]
  rw [MvPolynomial.esymm_eq_sum_monomial, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.eval_monomial, one_mul, hprod s]

lemma eTilde_homogeneous (n k : ℕ) :
    eTilde n k ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ k := by
  unfold eTilde
  rw [← MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k).smul_mem _ ?_
  rw [MvPolynomial.esymm_eq_sum_monomial]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  change (MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (1 : ℕ)) (1 : ℝ)).IsHomogeneous k
  intro t ht
  rw [MvPolynomial.coeff_monomial] at ht
  split_ifs at ht with hst
  · subst hst
    rw [map_sum]
    have h1 : ∀ i ∈ s, (Finsupp.weight (1 : Fin n → ℕ)) (Finsupp.single i (1 : ℕ)) = 1 :=
      fun i _ => by simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hcard]
  · exact absurd rfl ht

lemma hookPoly_homogeneous {n d : ℕ} (_hd : 1 ≤ d) (a : ℕ → ℝ) :
    hookPoly n d a ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ d := by
  unfold hookPoly
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi_le : i ≤ d := le_trans (Finset.mem_Icc.mp hi).2 (min_le_right n d)
  have h1 : (eTilde n 1) ^ (d - i) ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ (d - i) := by
    have hpow := (eTilde_homogeneous n 1).pow (d - i)
    simpa [mul_one] using hpow
  have hmul := h1.mul (eTilde_homogeneous n i)
  rw [Nat.sub_add_cancel hi_le] at hmul
  rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul]
  exact (MvPolynomial.homogeneousSubmodule (Fin n) ℝ d).smul_mem _ hmul

lemma hookPolyPg_homogeneous {n d : ℕ} (hd : 1 ≤ d) (g : Polynomial ℝ) :
    hookPolyPg n d g ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ d :=
  hookPoly_homogeneous hd (hookPolyPgCoeff d g)

lemma esymm_eval_const {n k : ℕ} (c : ℝ) :
    MvPolynomial.eval (fun _ : Fin n => c) (MvPolynomial.esymm (Fin n) ℝ k) =
      (Nat.choose n k : ℝ) * c ^ k := by
  rw [esymm_eval_eq_sum_prod]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∏ _i ∈ s, c = c ^ k := fun s hs => by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    nsmul_eq_mul]

lemma eTilde_eval_one {n k : ℕ} (hkn : k ≤ n) :
    MvPolynomial.eval (fun _ : Fin n => (1 : ℝ)) (eTilde n k) = 1 := by
  unfold eTilde
  rw [map_mul, MvPolynomial.eval_C, esymm_eval_const, one_pow, mul_one]
  have hpos : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  exact inv_mul_cancel₀ hpos

lemma hookPolyPg_eval_one {n d : ℕ} (hd : 1 ≤ d) (hnd : d ≤ n) (g : Polynomial ℝ) :
    MvPolynomial.eval (fun _ : Fin n => (1 : ℝ)) (hookPolyPg n d g) = g.coeff d := by
  unfold hookPolyPg hookPoly
  rw [min_eq_right hnd, map_sum]
  have hsum : ∑ i ∈ Finset.Icc 1 d,
      MvPolynomial.eval (fun _ : Fin n => (1 : ℝ))
        (MvPolynomial.C (hookPolyPgCoeff d g i) * eTilde n 1 ^ (d - i) * eTilde n i) =
      ∑ i ∈ Finset.Icc 1 d, hookPolyPgCoeff d g i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := le_trans (Finset.mem_Icc.mp hi).2 hnd
    rw [map_mul, map_mul, MvPolynomial.eval_C, map_pow, eTilde_eval_one (by omega),
      one_pow, mul_one, eTilde_eval_one hi_le, mul_one]
  rw [hsum]
  have hsplit : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1 : hookPolyPgCoeff d g 1 =
      normCoeff d g 0 - ∑ l ∈ Finset.Icc 2 d, hookPolyPgCoeff d g l := by
    simp only [hookPolyPgCoeff, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_Icc.mp hl
    simp [show l ≠ 1 by omega, hl'.1, hl'.2]
  rw [h1, sub_add_cancel]
  simp [normCoeff]

lemma rootPoly_eq_sum_esymm {n : ℕ} (x : Fin n → ℝ) :
    rootPoly x = ∑ k ∈ Finset.range (n + 1),
      C ((-1 : ℝ) ^ k * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ k)) * X ^ (n - k) := by
  unfold rootPoly
  have hprod : ∏ j : Fin n, (X - C (x j)) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ j ∈ s, (-C (x j))) * X ^ (n - s.card) := by
    have hsub : ∀ j : Fin n, (X - C (x j) : Polynomial ℝ) = (-C (x j)) + X := fun j => by ring
    simp_rw [hsub]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hcard : (Finset.univ \ s).card = n - s.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    rw [Finset.prod_const, hcard]
  rw [hprod]
  have hgroup :
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, (∏ j ∈ s, (-C (x j))) * X ^ (n - s.card) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (∏ j ∈ s, (-C (x j))) * X ^ (n - k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      (fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext s; simp [Finset.mem_powersetCard]
    rw [hfilt]
    refine Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2]
  rw [hgroup]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, esymm_eval_eq_sum_prod, Finset.mul_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hs).2, map_mul, map_pow, map_neg,
    map_one, map_prod]

lemma rootPoly_natDegree {n : ℕ} (x : Fin n → ℝ) : (rootPoly x).natDegree = n := by
  unfold rootPoly
  have hmon : ∀ j : Fin n, (X - C (x j) : Polynomial ℝ).Monic := fun j => Polynomial.monic_X_sub_C _
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => hmon j)]
  simp

lemma rootPoly_monic {n : ℕ} (x : Fin n → ℝ) : (rootPoly x).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)

lemma rootPoly_coeff_eq_esymm {n k : ℕ} (x : Fin n → ℝ) (hkn : k ≤ n) :
    (rootPoly x).coeff (n - k) =
      (-1 : ℝ) ^ k * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ k) := by
  rw [rootPoly_eq_sum_esymm, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : n - k ≠ n - j := by omega
    exact ite_eq_right hne
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hmem

lemma normCoeff_rootPoly {n k : ℕ} (x : Fin n → ℝ) (hkn : k ≤ n) :
    normCoeff n (rootPoly x) k = (-1 : ℝ) ^ k * MvPolynomial.eval x (eTilde n k) := by
  unfold normCoeff eTilde
  rw [rootPoly_coeff_eq_esymm x hkn, map_mul, MvPolynomial.eval_C]
  ring

lemma rootPoly_mem_polyZeroSum {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    rootPoly x ∈ polyZeroSum n := by
  change rootPoly x ∈ Polynomial.degreeLT ℝ (n + 1) ∧
    rootPoly x ∈ LinearMap.ker (Polynomial.lcoeff ℝ (n - 1))
  refine ⟨?_, ?_⟩
  · rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by rw [rootPoly_natDegree]; exact_mod_cast Nat.lt_succ_self n)
  · rw [LinearMap.mem_ker, Polynomial.lcoeff_apply, rootPoly_coeff_eq_esymm x hn]
    have he1 : MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ 1) = ∑ i, x i := by
      rw [esymm_eval_eq_sum_prod]
      refine Finset.sum_bij (fun s hs => (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2).choose)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs₁).2).choose_spec
        have h2 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs₂).2).choose_spec
        rw [h1, h2, heq]
      · intro i _
        refine ⟨{i}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩, ?_⟩
        have h1 := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
        exact (Finset.singleton_injective h1).symm
      · intro s hs
        have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2).choose_spec
        conv_lhs => rw [h1]
        simp
    rw [he1, hx, mul_zero]

lemma eTilde_one_eval {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial.eval x (eTilde n 1) = (n : ℝ)⁻¹ * ∑ i, x i := by
  unfold eTilde
  rw [map_mul, MvPolynomial.eval_C, Nat.choose_one_right, esymm_eval_eq_sum_prod]
  congr 1
  refine Finset.sum_bij
    (fun s hs => (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2).choose)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro s₁ hs₁ s₂ hs₂ heq
    have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs₁).2).choose_spec
    have h2 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs₂).2).choose_spec
    rw [h1, h2, heq]
  · intro i _
    refine ⟨{i}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩, ?_⟩
    have h1 := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
    exact (Finset.singleton_injective h1).symm
  · intro s hs
    have h1 := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2).choose_spec
    conv_lhs => rw [h1]
    simp

lemma choose_sub_mul_choose {n k j : ℕ} (hjk : j ≤ k) (_hkn : k ≤ n) :
    Nat.choose (n - j) (k - j) * Nat.choose n j = Nat.choose n k * Nat.choose k j := by
  have h1 : Nat.choose n k * Nat.choose k j = Nat.choose n j * Nat.choose (n - j) (k - j) :=
    Nat.choose_mul (n := n) hjk
  linarith

lemma eTilde_eval_sub_const {n k : ℕ} (hkn : k ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    MvPolynomial.eval (fun r => x r - t) (eTilde n k) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (-t) ^ (k - j) * MvPolynomial.eval x (eTilde n j) := by
  have hcomp : rootPoly (fun r => x r - t) = (rootPoly x).comp (X + C t) := by
    unfold rootPoly
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [sub_eq_add_neg, add_assoc]
  have hcoeff := congrArg (fun q => q.coeff (n - k)) hcomp
  rw [rootPoly_coeff_eq_esymm (fun r => x r - t) hkn] at hcoeff
  have hrhs : ((rootPoly x).comp (X + C t)).coeff (n - k) =
      ∑ j ∈ Finset.range (k + 1),
        (rootPoly x).coeff (n - j) * (Nat.choose (n - j) (k - j) : ℝ) * t ^ (k - j) := by
    conv_lhs => rw [rootPoly_eq_sum_esymm]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((C ((-1 : ℝ) ^ j * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ j)) *
          X ^ (n - j)).comp (X + C t)).coeff (n - k) =
        if j ≤ k then (rootPoly x).coeff (n - j) * (Nat.choose (n - j) (k - j) : ℝ) * t ^ (k - j)
        else 0 := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, ← rootPoly_coeff_eq_esymm x hjn]
      rw [add_pow, Polynomial.finsetSum_coeff]
      have hterm_bin : ∀ m : ℕ,
          (X ^ m * C t ^ (n - j - m) * ((Nat.choose (n - j) m : ℕ) : Polynomial ℝ)).coeff (n - k) =
          if n - k = m then t ^ (n - j - m) * (Nat.choose (n - j) m : ℝ) else 0 := by
        intro m
        have hrew : (X ^ m * C t ^ (n - j - m) * ((Nat.choose (n - j) m : ℕ) : Polynomial ℝ)) =
            C (t ^ (n - j - m) * (Nat.choose (n - j) m : ℝ)) * X ^ m := by
          rw [map_mul, map_pow, map_natCast]; ring
        rw [hrew, Polynomial.coeff_C_mul_X_pow]
      simp_rw [hterm_bin]
      by_cases hjk : j ≤ k
      · rw [ite_eq_left hjk]
        rw [Finset.sum_eq_single (n - k)]
        · have hsub1 : n - j - (n - k) = k - j := by omega
          have hch : Nat.choose (n - j) (n - k) = Nat.choose (n - j) (k - j) := by
            rw [← Nat.choose_symm (show n - k ≤ n - j by omega), hsub1]
          rw [ite_eq_left rfl, hsub1, hch]; ring
        · intro m _ hm; exact ite_eq_right (Ne.symm hm)
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right hjk, Finset.sum_eq_zero, mul_zero]
        intro m hm
        have hm' := Finset.mem_range.mp hm
        exact ite_eq_right (by omega)
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.range (n + 1)).filter (fun j => j ≤ k) = Finset.range (k + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [hrhs] at hcoeff
  have hcnk : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have h1 : MvPolynomial.eval (fun r => x r - t) (eTilde n k) =
      (-1 : ℝ) ^ k * ((Nat.choose n k : ℝ)⁻¹ *
        ((-1 : ℝ) ^ k * MvPolynomial.eval (fun r => x r - t) (MvPolynomial.esymm (Fin n) ℝ k))) := by
    unfold eTilde
    rw [map_mul, MvPolynomial.eval_C]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination -hsq * (Nat.choose n k : ℝ)⁻¹ *
      MvPolynomial.eval (fun r => x r - t) (MvPolynomial.esymm (Fin n) ℝ k)
  rw [h1, hcoeff, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjn : j ≤ n := le_trans hjk hkn
  have hcnj : (Nat.choose n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
  rw [rootPoly_coeff_eq_esymm x hjn]
  unfold eTilde
  rw [map_mul, MvPolynomial.eval_C]
  have hch_real : (Nat.choose (n - j) (k - j) : ℝ) * (Nat.choose n j : ℝ) =
      (Nat.choose n k : ℝ) * (Nat.choose k j : ℝ) := by
    exact_mod_cast choose_sub_mul_choose hjk hkn
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ j * t ^ (k - j) = (-t) ^ (k - j) := by
    rw [neg_eq_neg_one_mul t, mul_pow, ← pow_add]
    have hsign : (-1 : ℝ) ^ (k + j) = (-1 : ℝ) ^ (k - j) := by
      have hk : k + j = (k - j) + (j + j) := by omega
      rw [hk, pow_add, ← two_mul, pow_mul]; norm_num
    rw [hsign]
  have hcalc : (Nat.choose n k : ℝ)⁻¹ * (Nat.choose (n - j) (k - j) : ℝ) =
      (Nat.choose k j : ℝ) * (Nat.choose n j : ℝ)⁻¹ := by
    field_simp [hcnk, hcnj]
    linarith
  calc (-1 : ℝ) ^ k * ((Nat.choose n k : ℝ)⁻¹ *
        ((-1 : ℝ) ^ j * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ j) *
          (Nat.choose (n - j) (k - j) : ℝ) * t ^ (k - j)))
      = ((Nat.choose n k : ℝ)⁻¹ * (Nat.choose (n - j) (k - j) : ℝ)) *
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ j * t ^ (k - j)) *
          MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ j) := by ring
    _ = ((Nat.choose k j : ℝ) * (Nat.choose n j : ℝ)⁻¹) * (-t) ^ (k - j) *
          MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ j) := by rw [hcalc, hpow]
    _ = (Nat.choose k j : ℝ) * (-t) ^ (k - j) *
          ((Nat.choose n j : ℝ)⁻¹ * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ j)) := by ring

lemma binomial_inversion_Icc {d k : ℕ} (_hk : 2 ≤ k) (hkd : k ≤ d) (c : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc k d,
      (∑ j ∈ Finset.Icc i d, (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ) * c j) *
        (Nat.choose i k : ℝ) = c k := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma']
  have hswap :
      ∑ x ∈ (Finset.Icc k d).sigma (fun i => Finset.Icc i d),
        (-1 : ℝ) ^ (x.2 - x.1) * (Nat.choose x.2 x.1 : ℝ) * c x.2 * (Nat.choose x.1 k : ℝ) =
      ∑ j ∈ Finset.Icc k d,
        c j * ∑ i ∈ Finset.Icc k j,
          (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ) * (Nat.choose i k : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨le_trans hx.1.1 hx.2.1, hx.2.2⟩, ⟨hx.1.1, hx.2.1⟩⟩
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂; simp at h; simp [h]
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
      refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hy.2.1, le_trans hy.2.2 hy.1.2⟩, ⟨hy.2.2, hy.1.2⟩⟩
    · intro x _; ring
  rw [hswap, Finset.sum_eq_single k]
  · simp
  · intro j hj hjk
    have hkj : k < j := lt_of_le_of_ne (Finset.mem_Icc.mp hj).1 (Ne.symm hjk)
    have hinner : ∑ i ∈ Finset.Icc k j,
        (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ) * (Nat.choose i k : ℝ) = 0 := by
      have hre : ∑ i ∈ Finset.Icc k j,
          (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ) * (Nat.choose i k : ℝ) =
          (Nat.choose j k : ℝ) * ∑ m ∈ Finset.range (j - k + 1),
            (-1 : ℝ) ^ (j - k - m) * (Nat.choose (j - k) m : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ => i - k) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
        · intro m hm
          have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact ⟨k + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have hi' := Finset.mem_Icc.mp hi
          have hsub : j - i = j - k - (i - k) := by omega
          have hch : (Nat.choose j i : ℝ) * (Nat.choose i k : ℝ) =
              (Nat.choose j k : ℝ) * (Nat.choose (j - k) (i - k) : ℝ) := by
            have h := Nat.choose_mul (n := j) hi'.1
            exact_mod_cast h
          rw [hsub]
          linear_combination (-1 : ℝ) ^ (j - k - (i - k)) * hch
      rw [hre]
      have hbin : ∑ m ∈ Finset.range (j - k + 1),
          (-1 : ℝ) ^ (j - k - m) * (Nat.choose (j - k) m : ℝ) = ((1 : ℝ) + (-1 : ℝ)) ^ (j - k) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun m _ => by simp [mul_comm]
      rw [hbin, add_neg_cancel, zero_pow (by omega), mul_zero]
    rw [hinner, mul_zero]
  · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hkd⟩) hmem

lemma hookPoly_slice_eq_sum {n d : ℕ} (hd : 1 ≤ d) (hnd : d ≤ n) (a : ℕ → ℝ)
    (x : Fin n → ℝ) (hx : ∑ r, x r = 0) :
    C ((-1 : ℝ) ^ d) * slicePoly (hookPoly n d a) x (fun _ => -1) =
      ∑ j ∈ Finset.range (d + 1),
        if j = 1 then 0
        else C ((∑ i ∈ Finset.Icc (max 1 j) d, a i * (Nat.choose i j : ℝ)) *
          normCoeff n (rootPoly x) j) * X ^ (d - j) := by
  have heval : ∀ t : ℝ,
      (C ((-1 : ℝ) ^ d) * slicePoly (hookPoly n d a) x (fun _ => -1)).eval t =
      (∑ j ∈ Finset.range (d + 1),
        if j = 1 then 0
        else C ((∑ i ∈ Finset.Icc (max 1 j) d, a i * (Nat.choose i j : ℝ)) *
          normCoeff n (rootPoly x) j) * X ^ (d - j)).eval t := by
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_C, slicePoly_eval]
    have hvec : (fun j => x j + (-1 : ℝ) * t) = (fun j => x j - t) := by ext j; ring
    rw [hvec]
    unfold hookPoly
    rw [min_eq_right hnd, map_sum, Finset.mul_sum]
    have he1_sub : MvPolynomial.eval (fun r => x r - t) (eTilde n 1) = -t := by
      rw [eTilde_one_eval]
      have hsum : ∑ r : Fin n, (x r - t) = -(n : ℝ) * t := by
        rw [Finset.sum_sub_distrib, hx, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      rw [hsum]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hterm : ∀ i ∈ Finset.Icc 1 d,
        (-1 : ℝ) ^ d * MvPolynomial.eval (fun r => x r - t)
          (MvPolynomial.C (a i) * eTilde n 1 ^ (d - i) * eTilde n i) =
        ∑ j ∈ Finset.range (i + 1),
          (a i * (Nat.choose i j : ℝ)) * normCoeff n (rootPoly x) j * t ^ (d - j) := by
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      rw [map_mul, map_mul, MvPolynomial.eval_C, map_pow, he1_sub,
        eTilde_eval_sub_const (le_trans hi'.2 hnd) x t, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjn : j ≤ n := le_trans (le_trans hji hi'.2) hnd
      rw [normCoeff_rootPoly x hjn]
      have hpow1 : (-t) ^ (d - i) * (-t) ^ (i - j) = (-1 : ℝ) ^ (d - j) * t ^ (d - j) := by
        rw [← pow_add, show d - i + (i - j) = d - j by omega, neg_eq_neg_one_mul, mul_pow]
      have hsign : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - j) = (-1 : ℝ) ^ j := by
        rw [← pow_add]
        have heq : d + (d - j) = j + 2 * (d - j) := by omega
        rw [heq, pow_add, pow_mul]; norm_num
      calc (-1 : ℝ) ^ d * (a i * (-t) ^ (d - i) *
            ((Nat.choose i j : ℝ) * (-t) ^ (i - j) * MvPolynomial.eval x (eTilde n j)))
          = a i * (Nat.choose i j : ℝ) * ((-1 : ℝ) ^ d * ((-t) ^ (d - i) * (-t) ^ (i - j))) *
              MvPolynomial.eval x (eTilde n j) := by ring
        _ = a i * (Nat.choose i j : ℝ) * (((-1 : ℝ) ^ d * (-1 : ℝ) ^ (d - j)) * t ^ (d - j)) *
              MvPolynomial.eval x (eTilde n j) := by rw [hpow1]; ring
        _ = a i * (Nat.choose i j : ℝ) * ((-1 : ℝ) ^ j * MvPolynomial.eval x (eTilde n j)) *
              t ^ (d - j) := by rw [hsign]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sigma']
    rw [Polynomial.eval_finsetSum]
    have hswap :
        ∑ p ∈ (Finset.Icc 1 d).sigma (fun i => Finset.range (i + 1)),
          (a p.1 * (Nat.choose p.1 p.2 : ℝ)) * normCoeff n (rootPoly x) p.2 * t ^ (d - p.2) =
        ∑ j ∈ Finset.range (d + 1),
          (∑ i ∈ Finset.Icc (max 1 j) d, a i * (Nat.choose i j : ℝ)) *
            normCoeff n (rootPoly x) j * t ^ (d - j) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢
        exact ⟨by omega, by omega, hp.1.2⟩
      · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp at h; simp [h]
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
        exact ⟨⟨by omega, hq.2.2⟩, by omega⟩
      · intro p _; rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj1 : j = 1
    · subst hj1
      rw [ite_eq_left rfl, Polynomial.eval_zero, normCoeff_rootPoly x (by omega), eTilde_one_eval, hx]
      simp
    · rw [ite_eq_right hj1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
  -- Two polynomials agreeing at all real points are equal.
  have hdiff : ∀ t : ℝ,
      (C ((-1 : ℝ) ^ d) * slicePoly (hookPoly n d a) x (fun _ => -1) -
        ∑ j ∈ Finset.range (d + 1),
          if j = 1 then 0
          else C ((∑ i ∈ Finset.Icc (max 1 j) d, a i * (Nat.choose i j : ℝ)) *
            normCoeff n (rootPoly x) j) * X ^ (d - j)).eval t = 0 := by
    intro t; rw [Polynomial.eval_sub, heval t, sub_self]
  by_contra hne
  have hsub_ne : (C ((-1 : ℝ) ^ d) * slicePoly (hookPoly n d a) x (fun _ => -1) -
      ∑ j ∈ Finset.range (d + 1),
        if j = 1 then 0
        else C ((∑ i ∈ Finset.Icc (max 1 j) d, a i * (Nat.choose i j : ℝ)) *
          normCoeff n (rootPoly x) j) * X ^ (d - j)) ≠ 0 := sub_ne_zero.mpr hne
  set D := C ((-1 : ℝ) ^ d) * slicePoly (hookPoly n d a) x (fun _ => -1) -
      ∑ j ∈ Finset.range (d + 1),
        if j = 1 then 0
        else C ((∑ i ∈ Finset.Icc (max 1 j) d, a i * (Nat.choose i j : ℝ)) *
          normCoeff n (rootPoly x) j) * X ^ (d - j)
  let S : Finset ℝ := Finset.image (fun m : Fin (D.natDegree + 1) => (m.val : ℝ)) Finset.univ
  have hScard : S.card = D.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (Nat.cast_injective h)),
      Finset.card_fin]
  have hle : S.val ≤ D.roots := by
    rw [Multiset.le_iff_count]
    intro r
    by_cases hr : r ∈ S
    · rw [Multiset.count_eq_one_of_mem S.nodup hr]
      exact Nat.one_le_iff_ne_zero.mpr
        (Multiset.count_pos.mpr ((Polynomial.mem_roots hsub_ne).mpr (hdiff r))).ne'
    · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le _
  have hcard1 := Multiset.card_le_card hle
  have hcard2 := Polynomial.card_roots' D
  change S.card ≤ D.roots.card at hcard1
  omega

/-- Master identity: on the zero-sum hyperplane `{∑ x_r = 0}`,
`(-1)^d * p_g(x - t 1) = T_g(h_x)(t)`. -/
theorem hookPolyPg_slice_eq_TgOp {n d : ℕ} (hd : 1 ≤ d) (hnd : d ≤ n) (g : Polynomial ℝ)
    (x : Fin n → ℝ) (hx : ∑ r, x r = 0) :
    C ((-1 : ℝ) ^ d) * slicePoly (hookPolyPg n d g) x (fun _ => -1) = TgOp n d g (rootPoly x) := by
  unfold hookPolyPg TgOp
  rw [hookPoly_slice_eq_sum hd hnd (hookPolyPgCoeff d g) x hx]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hj1 : j = 1
  · simp [hj1]
  · rw [ite_eq_right hj1, ite_eq_right hj1]
    congr 2
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.max_eq_left (Nat.zero_le 1), Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.cast_zero, sub_zero, div_one, one_mul]
      have hsplit : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1 : hookPolyPgCoeff d g 1 =
          normCoeff d g 0 - ∑ l ∈ Finset.Icc 2 d, hookPolyPgCoeff d g l := by
        simp only [hookPolyPgCoeff, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' := Finset.mem_Icc.mp hl
        simp [show l ≠ 1 by omega, hl'.1, hl'.2]
      rw [h1, sub_add_cancel]
    · have hj2 : 2 ≤ j := by omega
      rw [Nat.max_eq_right (by omega : 1 ≤ j)]
      have hsub : ∑ i ∈ Finset.Icc j d, hookPolyPgCoeff d g i * (Nat.choose i j : ℝ) =
          (Nat.choose d j : ℝ) * normCoeff d g j / (1 - (j : ℝ)) := by
        have hcongr : ∑ i ∈ Finset.Icc j d, hookPolyPgCoeff d g i * (Nat.choose i j : ℝ) =
            ∑ i ∈ Finset.Icc j d,
              (∑ m ∈ Finset.Icc i d,
                (-1 : ℝ) ^ (m - i) * (Nat.choose m i : ℝ) *
                  ((Nat.choose d m : ℝ) * normCoeff d g m / (1 - (m : ℝ)))) *
                (Nat.choose i j : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          simp [hookPolyPgCoeff, show i ≠ 1 by omega, show 2 ≤ i by omega, hi'.2]
        rw [hcongr]
        exact binomial_inversion_Icc hj2 hjd _
      rw [hsub]; ring

theorem hookPolyPg_eval_eq_TgOp {n d : ℕ} (hd : 1 ≤ d) (hnd : d ≤ n) (g : Polynomial ℝ)
    (y : Fin n → ℝ) :
    let s : ℝ := (n : ℝ)⁻¹ * ∑ i, y i
    (-1 : ℝ) ^ d * MvPolynomial.eval y (hookPolyPg n d g) =
      (TgOp n d g (rootPoly (fun i => y i - s))).eval (-s) := by
  intro s
  have hx_sum : ∑ i : Fin n, (y i - s) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [s]; field_simp [hn0]; ring
  have h := congrArg (fun q => q.eval (-s)) (hookPolyPg_slice_eq_TgOp hd hnd g (fun i => y i - s) hx_sum)
  rw [Polynomial.eval_mul, Polynomial.eval_C, slicePoly_eval] at h
  have hvec : (fun j => y j - s + (-1 : ℝ) * -s) = y := by ext j; ring
  rwa [hvec] at h

lemma normCoeff_g0Plus {d k : ℕ} (hd : 1 ≤ d) (hkd : k ≤ d) :
    normCoeff d (g0Plus d) k = 1 - (k : ℝ) := by
  unfold normCoeff g0Plus
  have hbin : (X + 1 : Polynomial ℝ) ^ (d - 1) =
      ∑ j ∈ Finset.range d, C (Nat.choose (d - 1) j : ℝ) * X ^ j := by
    rw [add_pow, show d - 1 + 1 = d by omega]
    refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  have hcoeff_pow : ∀ m, ((X + 1 : Polynomial ℝ) ^ (d - 1)).coeff m = (Nat.choose (d - 1) m : ℝ) := by
    intro m
    rw [hbin, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < d
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [Ne.symm hjm]
      · intro h; exact absurd (Finset.mem_range.mpr hm) h
    · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      intro j hj; have := Finset.mem_range.mp hj; exact ite_eq_right (show m ≠ j by omega)
  have hg_coeff : ((X - C ((d : ℝ) - 1)) * (X + 1) ^ (d - 1)).coeff (d - k) =
      (if k = d then 0 else (Nat.choose (d - 1) (d - k - 1) : ℝ)) -
      ((d : ℝ) - 1) * (Nat.choose (d - 1) (d - k) : ℝ) := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcoeff_pow]
    congr 1
    by_cases hkd' : k = d
    · subst hkd'; simp
    · rw [ite_eq_right hkd']
      conv_lhs => rw [show d - k = (d - k - 1) + 1 by omega, Polynomial.coeff_X_mul, hcoeff_pow]
  rw [hg_coeff]
  have hcdk : (Nat.choose d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
  rw [div_eq_iff hcdk]
  by_cases hkd' : k = d
  · subst hkd'; simp
  · rw [ite_eq_right hkd']
    have h1 : Nat.choose (d - 1) (d - k - 1) = Nat.choose (d - 1) k := by
      rw [← Nat.choose_symm (by omega : k ≤ d - 1), show d - 1 - k = d - k - 1 by omega]
    by_cases hk0 : k = 0
    · subst hk0; simp [Nat.choose_eq_zero_of_lt (by omega : d - 1 < d)]
    · have h2 : Nat.choose (d - 1) (d - k) = Nat.choose (d - 1) (k - 1) := by
        rw [← Nat.choose_symm (by omega : k - 1 ≤ d - 1), show d - 1 - (k - 1) = d - k by omega]
      rw [h1, h2]
      have hid1 : (d : ℝ) * (Nat.choose (d - 1) k : ℝ) = ((d : ℝ) - k) * (Nat.choose d k : ℝ) := by
        have hnat : d * Nat.choose (d - 1) k = (d - k) * Nat.choose d k := by
          have hch := Nat.choose_mul (n := d) (k := d - k) (s := 1) (by omega : 1 ≤ d - k)
          simp only [Nat.choose_one_right] at hch
          have hsub1 : Nat.choose d (d - k) = Nat.choose d k := Nat.choose_symm hkd
          have hsub2 : Nat.choose (d - 1) (d - k - 1) = Nat.choose (d - 1) k := h1
          rw [hsub1, hsub2] at hch
          linarith
        have hcast : ((d : ℝ) - k) = ((d - k : ℕ) : ℝ) := by rw [Nat.cast_sub hkd]
        rw [hcast]; exact_mod_cast hnat
      have hid2 : (d : ℝ) * (Nat.choose (d - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose d k : ℝ) := by
        have hnat : d * Nat.choose (d - 1) (k - 1) = k * Nat.choose d k := by
          have hch := Nat.choose_mul (n := d) (k := k) (s := 1) (by omega : 1 ≤ k)
          simp only [Nat.choose_one_right] at hch
          linarith
        exact_mod_cast hnat
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ hd0
      calc (d : ℝ) * ((Nat.choose (d - 1) k : ℝ) - ((d : ℝ) - 1) * (Nat.choose (d - 1) (k - 1) : ℝ))
          = (d : ℝ) * (Nat.choose (d - 1) k : ℝ) -
              ((d : ℝ) - 1) * ((d : ℝ) * (Nat.choose (d - 1) (k - 1) : ℝ)) := by ring
        _ = ((d : ℝ) - k) * (Nat.choose d k : ℝ) -
              ((d : ℝ) - 1) * ((k : ℝ) * (Nat.choose d k : ℝ)) := by rw [hid1, hid2]
        _ = (d : ℝ) * ((1 - (k : ℝ)) * (Nat.choose d k : ℝ)) := by ring

lemma TgOp_g0Plus {d : ℕ} (hd : 1 ≤ d) {g : Polynomial ℝ} (hg : g ∈ polyZeroSum d) :
    TgOp d d g (g0Plus d) = g := by
  have hdeg : g.natDegree ≤ d := by
    have hlt := Polynomial.mem_degreeLT.mp hg.1
    by_cases hg0 : g = 0
    · simp [hg0]
    · rw [Polynomial.degree_eq_natDegree hg0] at hlt
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  have hc1 : g.coeff (d - 1) = 0 := by
    have hker := LinearMap.mem_ker.mp hg.2
    simpa [Polynomial.lcoeff_apply] using hker
  ext m
  unfold TgOp
  rw [Polynomial.finsetSum_coeff]
  by_cases hmd : m ≤ d
  · rw [Finset.sum_eq_single (d - m)]
    · by_cases h1 : d - m = 1
      · rw [ite_eq_left h1, Polynomial.coeff_zero]
        have hm : m = d - 1 := by omega
        rw [hm, hc1]
      · rw [ite_eq_right h1, Polynomial.coeff_C_mul_X_pow, ite_eq_left (Nat.sub_sub_self hmd).symm]
        rw [normCoeff_g0Plus hd (Nat.sub_le d m)]
        have hden : 1 - ((d - m : ℕ) : ℝ) ≠ 0 := by
          intro h0
          have h1' : ((d - m : ℕ) : ℝ) = (1 : ℕ) := by push_cast; linarith
          exact h1 (Nat.cast_injective h1')
        have hch : (Nat.choose d (d - m) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le d m)).ne'
        unfold normCoeff
        rw [Nat.sub_sub_self hmd]
        field_simp [hden, hch]
    · intro k hk hkne
      by_cases hk1 : k = 1
      · simp [hk1]
      · rw [ite_eq_right hk1, Polynomial.coeff_C_mul_X_pow]
        have hkd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact ite_eq_right (by omega)
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (not_le.mp hmd))]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hk1 : k = 1
    · simp [hk1]
    · rw [ite_eq_right hk1, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

lemma TgOp_scale_rootPoly {n d : ℕ} (hnd : d ≤ n) (g : Polynomial ℝ) (x : Fin n → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    TgOp n d g (rootPoly (fun i => c * x i)) =
      C (c ^ d) * (TgOp n d g (rootPoly x)).comp (C c⁻¹ * X) := by
  have hnorm : ∀ k ≤ n,
      normCoeff n (rootPoly (fun i => c * x i)) k = c ^ k * normCoeff n (rootPoly x) k := by
    intro k hkn
    rw [normCoeff_rootPoly _ hkn, normCoeff_rootPoly _ hkn]
    have hhom : (eTilde n k).IsHomogeneous k := eTilde_homogeneous n k
    have hsc : MvPolynomial.eval (fun i => c * x i) (eTilde n k) =
        c ^ k * MvPolynomial.eval x (eTilde n k) := by
      unfold eTilde
      rw [map_mul, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_C,
        esymm_eval_eq_sum_prod, esymm_eval_eq_sum_prod]
      have hsum : ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, (c * x i) =
          c ^ k * ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
      rw [hsum]; ring
    rw [hsc]; ring
  unfold TgOp
  rw [Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hk1 : k = 1
  · simp [hk1]
  · rw [ite_eq_right hk1, ite_eq_right hk1, hnorm k (le_trans hkd hnd)]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
      ← map_pow]
    have hpow : c ^ d * (c⁻¹) ^ (d - k) = c ^ k := by
      rw [inv_pow]
      have hsplit : c ^ d = c ^ k * c ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hkd]
      rw [hsplit]
      field_simp [pow_ne_zero (d - k) hc]
    calc C ((Nat.choose d k : ℝ) * normCoeff d g k * (c ^ k * normCoeff n (rootPoly x) k) /
            (1 - (k : ℝ))) * X ^ (d - k)
        = C (c ^ d) * C ((c⁻¹) ^ (d - k)) *
            C ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff n (rootPoly x) k /
              (1 - (k : ℝ))) * X ^ (d - k) := by
          rw [← map_mul, hpow, ← map_mul]; congr 2; ring
      _ = C (c ^ d) *
            (C ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff n (rootPoly x) k /
              (1 - (k : ℝ))) * (C (c⁻¹ ^ (d - k)) * X ^ (d - k))) := by ring

lemma TgOp_add_right (n d : ℕ) (g h₁ h₂ : Polynomial ℝ) :
    TgOp n d g (h₁ + h₂) = TgOp n d g h₁ + TgOp n d g h₂ := by
  unfold TgOp normCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk1 : k = 1
  · simp [hk1]
  · rw [ite_eq_right hk1, ite_eq_right hk1, ite_eq_right hk1, Polynomial.coeff_add]
    have h : (Nat.choose d k : ℝ) * (g.coeff (d - k) / (Nat.choose d k : ℝ)) *
        ((h₁.coeff (n - k) + h₂.coeff (n - k)) / (Nat.choose n k : ℝ)) / (1 - (k : ℝ)) =
        (Nat.choose d k : ℝ) * (g.coeff (d - k) / (Nat.choose d k : ℝ)) *
          (h₁.coeff (n - k) / (Nat.choose n k : ℝ)) / (1 - (k : ℝ)) +
        (Nat.choose d k : ℝ) * (g.coeff (d - k) / (Nat.choose d k : ℝ)) *
          (h₂.coeff (n - k) / (Nat.choose n k : ℝ)) / (1 - (k : ℝ)) := by ring
    rw [h, map_add, add_mul]

lemma TgOp_smul_right (n d : ℕ) (g : Polynomial ℝ) (c : ℝ) (h : Polynomial ℝ) :
    TgOp n d g (C c * h) = C c * TgOp n d g h := by
  unfold TgOp normCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk1 : k = 1
  · simp [hk1]
  · rw [ite_eq_right hk1, ite_eq_right hk1, Polynomial.coeff_C_mul]
    rw [← mul_assoc, ← map_mul]
    congr 2; ring

lemma TgOp_sub_right (n d : ℕ) (g h₁ h₂ : Polynomial ℝ) :
    TgOp n d g (h₁ - h₂) = TgOp n d g h₁ - TgOp n d g h₂ := by
  rw [sub_eq_add_neg, TgOp_add_right, show -h₂ = C (-1 : ℝ) * h₂ by simp, TgOp_smul_right]
  simp [sub_eq_add_neg]

/-! ### Section 3: Proposition 3.2 (Universal Apolarity Obstruction) -/

private lemma hasDerivAt_comp_add_coeff (p : Polynomial ℝ) (c : ℝ) (m : ℕ) :
    HasDerivAt (fun ε : ℝ => (p.comp (X + C (c * ε))).coeff m) (c * p.derivative.coeff m) 0 := by
  have hfun : ∀ ε : ℝ, (p.comp (X + C (c * ε))).coeff m =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        if m ≤ k then p.coeff k * (Nat.choose k m : ℝ) * (c * ε) ^ (k - m) else 0 := by
    intro ε
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
    have hterm_bin : ∀ j : ℕ,
        (X ^ j * C (c * ε) ^ (k - j) * ((Nat.choose k j : ℕ) : Polynomial ℝ)).coeff m =
        if m = j then (c * ε) ^ (k - j) * (Nat.choose k j : ℝ) else 0 := by
      intro j
      have hrew : (X ^ j * C (c * ε) ^ (k - j) * ((Nat.choose k j : ℕ) : Polynomial ℝ)) =
          C ((c * ε) ^ (k - j) * (Nat.choose k j : ℝ)) * X ^ j := by
        simp only [map_mul, map_pow, map_natCast]; ring
      rw [hrew, Polynomial.coeff_C_mul_X_pow]
    simp_rw [hterm_bin]
    by_cases hmk : m ≤ k
    · rw [ite_eq_left hmk, Finset.sum_eq_single m]
      · rw [ite_eq_left rfl]; ring
      · intro j _ hjm; exact ite_eq_right (Ne.symm hjm)
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [ite_eq_right hmk, Finset.sum_eq_zero, mul_zero]
      intro j hj; have := Finset.mem_range.mp hj; exact ite_eq_right (by omega)
  simp_rw [hfun]
  have hterm : ∀ k ∈ Finset.range (p.natDegree + 1),
      HasDerivAt (fun ε : ℝ => if m ≤ k then p.coeff k * (Nat.choose k m : ℝ) * (c * ε) ^ (k - m) else 0)
        (if k = m + 1 then c * ((m + 1 : ℕ) * p.coeff (m + 1)) else 0) 0 := by
    intro k _
    by_cases hmk : m ≤ k
    · simp only [hmk, ↓reduceIte]
      have hpow : HasDerivAt (fun ε : ℝ => (c * ε) ^ (k - m))
          (((k - m : ℕ) : ℝ) * (c * 0) ^ (k - m - 1) * c) 0 := by
        have hlin : HasDerivAt (fun ε : ℝ => c * ε) c 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
        have hp' := hlin.pow (k - m)
        have hfn : ((fun ε : ℝ => c * ε) ^ (k - m)) = fun ε : ℝ => (c * ε) ^ (k - m) := rfl
        rw [hfn] at hp'
        simpa [mul_assoc] using hp'
      have hmul := hpow.const_mul (p.coeff k * (Nat.choose k m : ℝ))
      convert hmul using 1
      by_cases hkm1 : k = m + 1
      · subst hkm1
        simp; ring
      · rw [ite_eq_right hkm1]
        rcases eq_or_lt_of_le hmk with rfl | hlt
        · simp
        · have hge2 : 2 ≤ k - m := by omega
          simp [zero_pow (show k - m - 1 ≠ 0 by omega)]
    · simp only [hmk, ↓reduceIte, show k ≠ m + 1 by omega]
      exact hasDerivAt_const 0 0
  have hsum := HasDerivAt.sum hterm
  have hsum_fn : (fun ε : ℝ => ∑ k ∈ Finset.range (p.natDegree + 1),
      if m ≤ k then p.coeff k * (Nat.choose k m : ℝ) * (c * ε) ^ (k - m) else 0) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        fun ε : ℝ => if m ≤ k then p.coeff k * (Nat.choose k m : ℝ) * (c * ε) ^ (k - m) else 0 := by
    ext ε; simp
  rw [hsum_fn]
  convert hsum using 1
  rw [Polynomial.coeff_derivative]
  by_cases hlt : m + 1 < p.natDegree + 1
  · rw [Finset.sum_eq_single (m + 1)]
    · simp [mul_comm]
    · intro k _ hk; exact ite_eq_right hk
    · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; ring
    · intro k hk; have := Finset.mem_range.mp hk; exact ite_eq_right (by omega)

private lemma dvd_pow_of_deriv_eval_zero {q : Polynomial ℝ} {u : ℝ} :
    ∀ {m : ℕ}, (∀ j < m, (Polynomial.derivative^[j] q).eval u = 0) → (X - C u) ^ m ∣ q := by
  intro m
  induction m generalizing q with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have h0 : q.eval u = 0 := h 0 (Nat.zero_lt_succ m)
    obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hder : ∀ j < m, (Polynomial.derivative^[j] q₁).eval u = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ihj =>
        intro hjm
        have hiter : ∀ k : ℕ,
            Polynomial.derivative^[k + 1] ((X - C u) * q₁) =
              (X - C u) * Polynomial.derivative^[k + 1] q₁ +
              C ((k + 1 : ℕ) : ℝ) * Polynomial.derivative^[k] q₁ := by
          intro k
          induction k with
          | zero =>
            rw [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq,
              Polynomial.derivative_mul, show (X - C u : Polynomial ℝ).derivative = 1 by simp]
            simp [add_comm]
          | succ k ihk =>
            have hstep_d : ∀ n, (Polynomial.derivative^[n] q₁).derivative =
                Polynomial.derivative^[n + 1] q₁ := fun n => (Function.iterate_succ_apply' _ n q₁).symm
            rw [Function.iterate_succ_apply', ihk, Polynomial.derivative_add,
              Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
              zero_mul, zero_add, show (X - C u : Polynomial ℝ).derivative = 1 by simp, one_mul,
              hstep_d (k + 1), hstep_d k]
            have hcast : C ((k + 1 + 1 : ℕ) : ℝ) = C ((k + 1 : ℕ) : ℝ) + 1 := by
              rw [← map_one C, ← map_add]; congr 1; push_cast; ring
            rw [hcast]; ring
        have hstep := h (j + 1) (Nat.succ_lt_succ hjm)
        rw [hq₁, hiter j, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, zero_add,
          Polynomial.eval_mul, Polynomial.eval_C] at hstep
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)) (by linarith)
    obtain ⟨r, hr⟩ := ih hder
    refine ⟨r, ?_⟩
    rw [hq₁, hr, pow_succ']; ring

private lemma deriv_iter_X_sub_C_pow (c : ℝ) :
    ∀ (j m : ℕ), Polynomial.derivative^[j] ((X - C c) ^ m) =
      C ((m.descFactorial j : ℕ) : ℝ) * (X - C c) ^ (m - j) := by
  intro j
  induction j with
  | zero => intro m; simp
  | succ j ih =>
    intro m
    rw [Function.iterate_succ_apply', ih m, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_pow,
      show (X - C c : Polynomial ℝ).derivative = 1 by simp, mul_one]
    rw [← mul_assoc, ← map_mul, Nat.descFactorial_succ]
    have hsub : m - j - 1 = m - (j + 1) := by omega
    rw [hsub]
    push_cast; ring_nf

private lemma linear_factor_through_ker {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (L : V →ₗ[ℝ] ℝ) (hker : LinearMap.ker f ≤ LinearMap.ker L) :
    ∃ ψ : W →ₗ[ℝ] ℝ, ∀ v : V, L v = ψ (f v) := by
  let Lq : (V ⧸ LinearMap.ker f) →ₗ[ℝ] ℝ := (LinearMap.ker f).liftQ L hker
  let e : (V ⧸ LinearMap.ker f) ≃ₗ[ℝ] LinearMap.range f := f.quotKerEquivRange
  let Lr : LinearMap.range f →ₗ[ℝ] ℝ := Lq.comp e.symm.toLinearMap
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let proj : W →ₗ[ℝ] LinearMap.range f := Submodule.projectionOnto (LinearMap.range f) K hK
  refine ⟨Lr.comp proj, fun v => ?_⟩
  simp only [LinearMap.comp_apply, Lr, proj, Lq]
  have hmem : f v ∈ LinearMap.range f := ⟨v, rfl⟩
  have hproj : Submodule.projectionOnto (LinearMap.range f) K hK (f v) = ⟨f v, hmem⟩ :=
    Submodule.projectionOnto_apply_left hK ⟨f v, hmem⟩
  rw [hproj]
  have he : e.symm ⟨f v, hmem⟩ = Submodule.Quotient.mk v := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change L v = (LinearMap.ker f).liftQ L hker (e.symm ⟨f v, hmem⟩)
  rw [he]
  rfl

/-- Proposition 3.2: Universal apolarity obstruction at nonzero singular points. -/
theorem proof_prop_3_2_apolarity
    {d : ℕ} (hd : 3 ≤ d)
    (g : Polynomial ℝ) (hg : InIntHPlus d g)
    (hhyp : IsHyperbolic (hookPolyPg d d g) (fun _ => 1))
    (x : Fin d → ℝ) (hx_sum : ∑ i, x i = 0) (hx_ne : x ≠ 0)
    (ξ : ℝ) (hξ : ξ ≠ 0)
    (hP0 : (TgOp d d g (rootPoly x)).eval ξ = 0)
    (hP1 : (TgOp d d g (rootPoly x)).derivative.eval ξ = 0)
    {r : ℕ} (hr : 2 ≤ r)
    (u : Fin r → ℝ) (hu : StrictMono u)
    (μ : Fin r → ℕ) (hμ_pos : ∀ α, 1 ≤ μ α)
    (hfac : rootPoly x = ∏ α : Fin r, (Polynomial.X - Polynomial.C (u α)) ^ μ α)
    (ν : Fin (d - 2) → ℝ) (hν_anti : StrictAnti ν) (hν_pos : ∀ l, 0 < ν l)
    (hν_root : ∀ l, (polarDeriv d g).eval (ν l) = 0) :
    ∃ Pα : Fin r → Polynomial ℝ,
      (∀ α, μ α ≤ 1 → Pα α = 0) ∧
      (∀ α, 2 ≤ μ α → (Pα α).natDegree ≤ μ α - 2) ∧
      (∏ l : Fin (d - 2), (Polynomial.C ξ + Polynomial.C (ν l) * Polynomial.X)) =
        ∑ α : Fin r, Pα α * (Polynomial.X - Polynomial.C (u α)) ^ (d - μ α) := by
  have _ := hx_ne
  have _ := hν_pos
  have hd_pos : 1 ≤ d := by omega
  -- Step 1: Apply Lemma 3.1 at y* = x - ξ * 1 to get ∇p_g(y*) = 0.
  let ystar : Fin d → ℝ := fun i => x i - ξ
  have hslice_eq : slicePoly (hookPolyPg d d g) ystar (fun _ => 1) =
      C ((-1 : ℝ) ^ d) * (TgOp d d g (rootPoly x)).comp (C ξ - X) := by
    have hev : ∀ t : ℝ,
        (slicePoly (hookPolyPg d d g) ystar (fun _ => 1)).eval t =
        (C ((-1 : ℝ) ^ d) * (TgOp d d g (rootPoly x)).comp (C ξ - X)).eval t := by
      intro t
      rw [slicePoly_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      have hmaster := congrArg (fun q => q.eval (ξ - t))
        (hookPolyPg_slice_eq_TgOp hd_pos le_rfl g x hx_sum)
      rw [Polynomial.eval_mul, Polynomial.eval_C, slicePoly_eval] at hmaster
      have hvec : (fun j => x j + (-1 : ℝ) * (ξ - t)) = (fun j => ystar j + 1 * t) := by
        ext j; simp only [ystar]; ring
      rw [hvec] at hmaster
      have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; simp
      calc MvPolynomial.eval (fun j => ystar j + 1 * t) (hookPolyPg d d g)
          = (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d *
              MvPolynomial.eval (fun j => ystar j + 1 * t) (hookPolyPg d d g)) := by
            linear_combination -hsq * MvPolynomial.eval (fun j => ystar j + 1 * t) (hookPolyPg d d g)
        _ = (-1 : ℝ) ^ d * (TgOp d d g (rootPoly x)).eval (ξ - t) := by rw [hmaster]
    by_contra hne
    set D := slicePoly (hookPolyPg d d g) ystar (fun _ => 1) -
      C ((-1 : ℝ) ^ d) * (TgOp d d g (rootPoly x)).comp (C ξ - X)
    have hDne : D ≠ 0 := sub_ne_zero.mpr hne
    let S : Finset ℝ := Finset.image (fun m : Fin (D.natDegree + 1) => (m.val : ℝ)) Finset.univ
    have hScard : S.card = D.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (Nat.cast_injective h)),
        Finset.card_fin]
    have hle : S.val ≤ D.roots := by
      rw [Multiset.le_iff_count]; intro z
      by_cases hz : z ∈ S
      · rw [Multiset.count_eq_one_of_mem S.nodup hz]
        exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_pos.mpr
          ((Polynomial.mem_roots hDne).mpr (by simp [D, hev z]))).ne'
      · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
    have h1 := Multiset.card_le_card hle
    have h2 := Polynomial.card_roots' D
    change S.card ≤ D.roots.card at h1; omega
  have hslice0 : (slicePoly (hookPolyPg d d g) ystar (fun _ => 1)).eval 0 = 0 := by
    rw [hslice_eq]; simp [hP0]
  have hslice1 : (slicePoly (hookPolyPg d d g) ystar (fun _ => 1)).derivative.eval 0 = 0 := by
    rw [hslice_eq, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_comp]
    simp [hP1]
  have hgrad0 : ∀ j : Fin d, MvPolynomial.eval ystar (MvPolynomial.pderiv j (hookPolyPg d d g)) = 0 :=
    proof_lem_3_1_hyp_sing hd_pos (hookPolyPg d d g) (hookPolyPg_homogeneous hd_pos g) hhyp
      ystar hslice0 hslice1
  -- Step 2: Differentiate (-1)^d * p_g(y* + ε e_j) = TgOp(rootPoly(x(ε)))(ξ - ε/d) at ε = 0.
  let qj : Fin d → Polynomial ℝ := fun j => ∏ i ∈ Finset.univ.erase j, (X - C (x i))
  have hTg_rj : ∀ j : Fin d,
      (TgOp d d g (C ((d : ℝ)⁻¹) * (rootPoly x).derivative - qj j)).eval ξ = 0 := by
    intro j
    have hLHS : HasDerivAt
        (fun ε : ℝ => (-1 : ℝ) ^ d * (slicePoly (hookPolyPg d d g) ystar (Pi.single j 1)).eval ε)
        0 0 := by
      have hd1 := (Polynomial.hasDerivAt (slicePoly (hookPolyPg d d g) ystar (Pi.single j 1)) 0).const_mul ((-1 : ℝ) ^ d)
      rw [slicePoly_single_deriv_eval_zero, hgrad0 j, mul_zero] at hd1
      exact hd1
    have hfun_eq : ∀ ε : ℝ,
        (-1 : ℝ) ^ d * (slicePoly (hookPolyPg d d g) ystar (Pi.single j 1)).eval ε =
        (TgOp d d g ((rootPoly x).comp (X + C ((d : ℝ)⁻¹ * ε)) -
          C ε * (qj j).comp (X + C ((d : ℝ)⁻¹ * ε)))).eval (ξ - (d : ℝ)⁻¹ * ε) := by
      intro ε
      rw [slicePoly_eval]
      set yε : Fin d → ℝ := fun i => ystar i + Pi.single (M := fun _ => ℝ) j (1 : ℝ) i * ε
      have hmaster := hookPolyPg_eval_eq_TgOp hd_pos le_rfl g yε
      have hmean : (d : ℝ)⁻¹ * ∑ i : Fin d, yε i = -ξ + (d : ℝ)⁻¹ * ε := by
        have hsum : ∑ i : Fin d, yε i = -(d : ℝ) * ξ + ε := by
          have h1 : ∑ i : Fin d, yε i =
              (∑ i : Fin d, x i) - (∑ _i : Fin d, ξ) +
              ∑ i : Fin d, Pi.single (M := fun _ => ℝ) j (1 : ℝ) i * ε := by
            simp only [yε, ystar, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [h1, hx_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            Finset.sum_eq_single j (fun i _ hij => by simp [Pi.single_eq_of_ne hij])
              (fun h => absurd (Finset.mem_univ j) h)]
          simp only [Pi.single_eq_same, one_mul]
          ring
        rw [hsum]
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hd0]
      have hneg_mean : -((d : ℝ)⁻¹ * ∑ i : Fin d, yε i) = ξ - (d : ℝ)⁻¹ * ε := by
        rw [hmean]; ring
      have hroot_eq : rootPoly (fun i => yε i - (d : ℝ)⁻¹ * ∑ k, yε k) =
          (rootPoly x).comp (X + C ((d : ℝ)⁻¹ * ε)) -
          C ε * (qj j).comp (X + C ((d : ℝ)⁻¹ * ε)) := by
        rw [hmean]
        unfold rootPoly
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i => X - C (x i)) (Finset.mem_univ j),
          Polynomial.mul_comp]
        have herase :
            ∏ i ∈ Finset.univ.erase j, (X - C (yε i - (-ξ + (d : ℝ)⁻¹ * ε))) =
            (qj j).comp (X + C ((d : ℝ)⁻¹ * ε)) := by
          simp only [qj, Polynomial.prod_comp]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp only [yε, ystar, Pi.single_eq_of_ne hij, zero_mul, add_zero, Polynomial.sub_comp,
            Polynomial.X_comp, Polynomial.C_comp, map_add, map_sub, map_neg]
          ring
        rw [herase]
        simp only [yε, ystar, Pi.single_eq_same, one_mul, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, map_add, map_sub, map_neg]
        ring
      rw [hmaster, hneg_mean, hroot_eq]
    have hRHS : HasDerivAt
        (fun ε : ℝ =>
          (TgOp d d g ((rootPoly x).comp (X + C ((d : ℝ)⁻¹ * ε)) -
            C ε * (qj j).comp (X + C ((d : ℝ)⁻¹ * ε)))).eval (ξ - (d : ℝ)⁻¹ * ε))
        ((TgOp d d g (C ((d : ℝ)⁻¹) * (rootPoly x).derivative - qj j)).eval ξ) 0 := by
      let H : ℝ → Polynomial ℝ := fun ε =>
        (rootPoly x).comp (X + C ((d : ℝ)⁻¹ * ε)) - C ε * (qj j).comp (X + C ((d : ℝ)⁻¹ * ε))
      let rj : Polynomial ℝ := C ((d : ℝ)⁻¹) * (rootPoly x).derivative - qj j
      have hH_deriv : ∀ m : ℕ, HasDerivAt (fun ε => (H ε).coeff m) (rj.coeff m) 0 := by
        intro m
        have h1 := hasDerivAt_comp_add_coeff (rootPoly x) (d : ℝ)⁻¹ m
        have h2_c : HasDerivAt (fun ε => ((qj j).comp (X + C ((d : ℝ)⁻¹ * ε))).coeff m)
            ((d : ℝ)⁻¹ * (qj j).derivative.coeff m) 0 :=
          hasDerivAt_comp_add_coeff (qj j) (d : ℝ)⁻¹ m
        have h2 : HasDerivAt (fun ε => ε * ((qj j).comp (X + C ((d : ℝ)⁻¹ * ε))).coeff m)
            ((qj j).coeff m) 0 := by
          have hm := (hasDerivAt_id (0 : ℝ)).mul h2_c
          have hfn : (id * fun ε : ℝ => ((qj j).comp (X + C ((d : ℝ)⁻¹ * ε))).coeff m) =
              fun ε => ε * ((qj j).comp (X + C ((d : ℝ)⁻¹ * ε))).coeff m := by
            ext ε; rfl
          rw [hfn] at hm
          simpa using hm
        have hsub := h1.sub h2
        convert hsub using 1
        · ext ε; simp [H, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        · simp [rj, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hH0 : H 0 = rootPoly x := by simp [H]
      have hterm : ∀ k ∈ Finset.range (d + 1),
          HasDerivAt
            (fun ε : ℝ =>
              (if k = 1 then (0 : Polynomial ℝ)
               else C ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff d (H ε) k /
                (1 - (k : ℝ))) * X ^ (d - k)).eval (ξ - (d : ℝ)⁻¹ * ε))
            ((if k = 1 then (0 : Polynomial ℝ)
              else C ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff d rj k /
                (1 - (k : ℝ))) * X ^ (d - k)).eval ξ +
             (-((d : ℝ)⁻¹)) *
             (if k = 1 then (0 : Polynomial ℝ)
              else C ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff d (rootPoly x) k /
                (1 - (k : ℝ))) * X ^ (d - k)).derivative.eval ξ) 0 := by
        intro k _
        by_cases hk1 : k = 1
        · simp only [hk1, ↓reduceIte, Polynomial.eval_zero, Polynomial.derivative_zero, mul_zero,
            add_zero]
          exact hasDerivAt_const 0 0
        · simp only [hk1, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
            zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
          set ck : ℝ := (Nat.choose d k : ℝ) * normCoeff d g k / ((Nat.choose d k : ℝ) * (1 - (k : ℝ)))
          have hcoeff_deriv : HasDerivAt
              (fun ε => (Nat.choose d k : ℝ) * normCoeff d g k * normCoeff d (H ε) k / (1 - (k : ℝ)))
              ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff d rj k / (1 - (k : ℝ))) 0 := by
            have hd' := ((hH_deriv (d - k)).div_const (Nat.choose d k : ℝ)).const_mul
              ((Nat.choose d k : ℝ) * normCoeff d g k) |>.div_const (1 - (k : ℝ))
            simpa [normCoeff] using hd'
          have hpow_deriv : HasDerivAt (fun ε => (ξ - (d : ℝ)⁻¹ * ε) ^ (d - k))
              (((d - k : ℕ) : ℝ) * ξ ^ (d - k - 1) * (-((d : ℝ)⁻¹))) 0 := by
            have hlin : HasDerivAt (fun ε => ξ - (d : ℝ)⁻¹ * ε) (-((d : ℝ)⁻¹)) 0 := by
              have hsub := (hasDerivAt_const (0 : ℝ) ξ).sub ((hasDerivAt_id (0 : ℝ)).const_mul (d : ℝ)⁻¹)
              have hfn : ((fun _ : ℝ => ξ) - fun y : ℝ => (d : ℝ)⁻¹ * id y) =
                  fun ε : ℝ => ξ - (d : ℝ)⁻¹ * ε := by ext ε; rfl
              rw [hfn] at hsub
              simpa using hsub
            have hp' := hlin.pow (d - k)
            have hfn : ((fun ε : ℝ => ξ - (d : ℝ)⁻¹ * ε) ^ (d - k)) =
                fun ε : ℝ => (ξ - (d : ℝ)⁻¹ * ε) ^ (d - k) := by ext ε; rfl
            rw [hfn] at hp'
            simpa [sub_zero, mul_zero] using hp'
          have hmul := hcoeff_deriv.mul hpow_deriv
          convert hmul using 1
          simp only [hH0, mul_zero, sub_zero]
          ring
      have hsum := HasDerivAt.sum hterm
      have hsum_eval :
          (fun ε : ℝ => (TgOp d d g (H ε)).eval (ξ - (d : ℝ)⁻¹ * ε)) =
          ∑ k ∈ Finset.range (d + 1),
            fun ε : ℝ =>
              (if k = 1 then (0 : Polynomial ℝ)
               else C ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff d (H ε) k /
                (1 - (k : ℝ))) * X ^ (d - k)).eval (ξ - (d : ℝ)⁻¹ * ε) := by
        ext ε; unfold TgOp; rw [Polynomial.eval_finsetSum, Finset.sum_apply]
      rw [hsum_eval]
      convert hsum using 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ k ∈ Finset.range (d + 1),
          (if k = 1 then (0 : Polynomial ℝ)
           else C ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff d rj k / (1 - (k : ℝ))) *
            X ^ (d - k)).eval ξ = (TgOp d d g rj).eval ξ := by
        unfold TgOp; rw [Polynomial.eval_finsetSum]
      have h2 : ∑ k ∈ Finset.range (d + 1),
          (if k = 1 then (0 : Polynomial ℝ)
           else C ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff d (rootPoly x) k /
            (1 - (k : ℝ))) * X ^ (d - k)).derivative.eval ξ =
          (TgOp d d g (rootPoly x)).derivative.eval ξ := by
        unfold TgOp; rw [map_sum, Polynomial.eval_finsetSum]
      rw [h1, h2, hP1, mul_zero, add_zero]
    have hRHS' : HasDerivAt
        (fun ε : ℝ => (-1 : ℝ) ^ d * (slicePoly (hookPolyPg d d g) ystar (Pi.single j 1)).eval ε)
        ((TgOp d d g (C ((d : ℝ)⁻¹) * (rootPoly x).derivative - qj j)).eval ξ) 0 := by
      simpa [hfun_eq] using hRHS
    exact (hRHS'.unique hLHS)
  -- Step 3: Build K and show L(K * B) = 0 for all B with B.natDegree ≤ r - 2.
  have hsum_μ : ∑ α : Fin r, μ α = d := by
    have hdeg := congrArg Polynomial.natDegree hfac
    rw [rootPoly_natDegree, Polynomial.natDegree_prod_of_monic _ _
      (fun α _ => (Polynomial.monic_X_sub_C _).pow _)] at hdeg
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
    exact hdeg.symm
  let K : Polynomial ℝ := ∏ α : Fin r, (X - C (u α)) ^ (μ α - 1)
  have hK_monic : K.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C _).pow _)
  have hK_deg : K.natDegree = d - r := by
    rw [Polynomial.natDegree_prod_of_monic _ _
      (fun α _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hsub : ∑ α : Fin r, (μ α - 1) + r = ∑ α : Fin r, μ α := by
      have : ∑ α : Fin r, (μ α - 1 + 1) = ∑ α : Fin r, μ α :=
        Finset.sum_congr rfl fun α _ => Nat.sub_add_cancel (hμ_pos α)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at this
      exact this
    omega
  have hr_le_d : r ≤ d := by
    have : ∑ _α : Fin r, 1 ≤ ∑ α : Fin r, μ α := Finset.sum_le_sum fun α _ => hμ_pos α
    simp [hsum_μ] at this; exact this
  have hfac_K : rootPoly x = K * ∏ α : Fin r, (X - C (u α)) := by
    rw [hfac, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (hμ_pos α)]
  -- Linear functional L(q) := (szegoComp (d - 2) (polarDeriv d g) q).eval ξ
  let L : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => (szegoComp (d - 2) (polarDeriv d g) q).eval ξ
      map_add' := fun q₁ q₂ => by
        unfold szegoComp normCoeff
        rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.coeff_add]
        ring
      map_smul' := fun c q => by
        unfold szegoComp normCoeff
        simp only [RingHom.id_apply, smul_eq_mul, Polynomial.eval_finsetSum, Finset.mul_sum,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.coeff_smul]
        refine Finset.sum_congr rfl fun k _ => by ring }
  -- Every u α equals x j for some j : Fin d.
  have hex_j : ∀ α : Fin r, ∃ j : Fin d, x j = u α := by
    intro α
    have hroot : (rootPoly x).eval (u α) = 0 := by
      rw [hfac, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ α) ?_
      have hpos : μ α ≠ 0 := (Nat.pos_of_ne_zero (by have := hμ_pos α; omega)).ne'
      simp [zero_pow hpos]
    unfold rootPoly at hroot
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨j, _, hj⟩ := hroot
    exact ⟨j, by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hj; linarith⟩
  choose jOf hjOf using hex_j
  have hQ_vanish : ∀ α β : Fin r, α ≠ β →
      L (K * ∏ γ ∈ (Finset.univ.erase α).erase β, (X - C (u γ))) = 0 := by
    intro α β hαβ
    set Qαβ : Polynomial ℝ := K * ∏ γ ∈ (Finset.univ.erase α).erase β, (X - C (u γ))
    have hmul_Q : (X - C (u α)) * (X - C (u β)) * Qαβ = rootPoly x := by
      rw [hfac_K]
      have hprod : (X - C (u α)) * (X - C (u β)) *
          ∏ γ ∈ (Finset.univ.erase α).erase β, (X - C (u γ)) =
          ∏ γ : Fin r, (X - C (u γ)) := by
        rw [mul_assoc,
          Finset.mul_prod_erase (Finset.univ.erase α) (fun γ => X - C (u γ))
            (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩),
          Finset.mul_prod_erase Finset.univ (fun γ => X - C (u γ)) (Finset.mem_univ α)]
      calc (X - C (u α)) * (X - C (u β)) * (K * ∏ γ ∈ (Finset.univ.erase α).erase β, (X - C (u γ)))
          = K * ((X - C (u α)) * (X - C (u β)) *
              ∏ γ ∈ (Finset.univ.erase α).erase β, (X - C (u γ))) := by ring
        _ = K * ∏ γ : Fin r, (X - C (u γ)) := by rw [hprod]
    have hq_mul : ∀ γ : Fin r, (X - C (u γ)) * qj (jOf γ) = rootPoly x := by
      intro γ
      rw [← hjOf γ]
      exact Finset.mul_prod_erase Finset.univ (fun i => X - C (x i)) (Finset.mem_univ (jOf γ))
    have hdiff_eq : qj (jOf β) - qj (jOf α) = C (u β - u α) * Qαβ := by
      have hne : (X - C (u α)) * (X - C (u β)) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
      apply mul_left_cancel₀ hne
      calc (X - C (u α)) * (X - C (u β)) * (qj (jOf β) - qj (jOf α))
          = (X - C (u α)) * ((X - C (u β)) * qj (jOf β)) -
            (X - C (u β)) * ((X - C (u α)) * qj (jOf α)) := by ring
        _ = (X - C (u α)) * rootPoly x - (X - C (u β)) * rootPoly x := by rw [hq_mul β, hq_mul α]
        _ = C (u β - u α) * rootPoly x := by simp [map_sub]; ring
        _ = (X - C (u α)) * (X - C (u β)) * (C (u β - u α) * Qαβ) := by rw [← hmul_Q]; ring
    have hTg_diff : (TgOp d d g (qj (jOf β) - qj (jOf α))).eval ξ = 0 := by
      have heq : qj (jOf β) - qj (jOf α) =
          (C ((d : ℝ)⁻¹) * (rootPoly x).derivative - qj (jOf α)) -
          (C ((d : ℝ)⁻¹) * (rootPoly x).derivative - qj (jOf β)) := by ring
      rw [heq, TgOp_sub_right, Polynomial.eval_sub, hTg_rj (jOf α), hTg_rj (jOf β), sub_self]
    rw [hdiff_eq, TgOp_smul_right, Polynomial.eval_mul, Polynomial.eval_C] at hTg_diff
    have hu_ne : u β - u α ≠ 0 := sub_ne_zero.mpr (fun h => hαβ (hu.injective h.symm))
    have hTg_Q : (TgOp d d g Qαβ).eval ξ = 0 := mul_left_cancel₀ hu_ne (by simpa using hTg_diff)
    have hQ_mem : Qαβ ∈ polyLe (d - 2) := by
      change Qαβ ∈ Polynomial.degreeLT ℝ (d - 2 + 1)
      rw [Polynomial.mem_degreeLT]
      have hQ_deg : Qαβ.natDegree ≤ d - 2 := by
        have h2 : (∏ γ ∈ (Finset.univ.erase α).erase β, (X - C (u γ))).natDegree ≤ r - 2 := by
          calc (∏ γ ∈ (Finset.univ.erase α).erase β, (X - C (u γ))).natDegree
              ≤ ∑ γ ∈ (Finset.univ.erase α).erase β, (X - C (u γ)).natDegree :=
                Polynomial.natDegree_prod_le _ _
            _ = ((Finset.univ.erase α).erase β).card := by simp
            _ = r - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ β⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_fin]
                omega
        exact le_trans Polynomial.natDegree_mul_le (by omega)
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega : Qαβ.natDegree < d - 2 + 1))
    have hsub := (proof_lem_2_2_subspace (by omega : 2 ≤ d) g (rootPoly x) Qαβ hg.1
      (rootPoly_mem_polyZeroSum hd_pos x hx_sum) hQ_mem).1
    rw [hsub, Polynomial.eval_mul, Polynomial.eval_C] at hTg_Q
    have hc_ne : -(1 / ((d : ℝ) * ((d : ℝ) - 1))) ≠ 0 := by
      have h1 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : (d : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero h1 h2))
    exact mul_left_cancel₀ hc_ne (by simpa [L] using hTg_Q)
  -- Lagrange interpolation: L(K * B) = 0 for all B with B.natDegree ≤ r - 2.
  have hL_KB : ∀ B : Polynomial ℝ, B.natDegree ≤ r - 2 → L (K * B) = 0 := by
    intro B hBdeg
    let W : Fin r → Polynomial ℝ := fun α => ∏ γ ∈ Finset.univ.erase α, (X - C (u γ))
    have hW_monic : ∀ α, (W α).Monic := fun α =>
      Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
    have hW_deg : ∀ α, (W α).natDegree = r - 1 := fun α => by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp [Finset.card_erase_of_mem]
    have hW_eval_ne : ∀ α, (W α).eval (u α) ≠ 0 := fun α => by
      simp only [W, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun γ hγ => ?_
      have hne := (Finset.mem_erase.mp hγ).1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (fun h => hne (hu.injective h.symm))
    let c : Fin r → ℝ := fun α => B.eval (u α) / (W α).eval (u α)
    have hB_eq : B = ∑ α : Fin r, C (c α) * W α := by
      set D := B - ∑ α : Fin r, C (c α) * W α
      have hDdeg : D.natDegree ≤ r - 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) ?_)
        refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun α _ => ?_)
        exact le_trans Polynomial.natDegree_mul_le (by simp [hW_deg α])
      have hDroot : ∀ α : Fin r, D.eval (u α) = 0 := by
        intro α
        simp only [D, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C]
        rw [Finset.sum_eq_single α]
        · simp only [c]; rw [div_mul_cancel₀ _ (hW_eval_ne α), sub_self]
        · intro β _ hβα
          have hzero : (W β).eval (u α) = 0 := by
            simp only [W, Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hβα.symm, Finset.mem_univ α⟩) (by simp)
          rw [hzero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ α) hmem
      by_contra hne
      have hDne : D ≠ 0 := sub_ne_zero.mpr hne
      let S : Finset ℝ := Finset.image u Finset.univ
      have hScard : S.card = r := by
        rw [Finset.card_image_of_injective _ hu.injective, Finset.card_fin]
      have hle : S.val ≤ D.roots := by
        rw [Multiset.le_iff_count]; intro z
        by_cases hz : z ∈ S
        · rw [Multiset.count_eq_one_of_mem S.nodup hz]
          obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hz
          exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_pos.mpr
            ((Polynomial.mem_roots hDne).mpr (hDroot α))).ne'
        · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
      have h1 := Multiset.card_le_card hle
      have h2 := Polynomial.card_roots' D
      change S.card ≤ D.roots.card at h1; omega
    have hsum_c : ∑ α : Fin r, c α = 0 := by
      have hc_top := congrArg (fun q => q.coeff (r - 1)) hB_eq
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < r - 1),
        Polynomial.finsetSum_coeff] at hc_top
      have hterm : ∀ α : Fin r, (C (c α) * W α).coeff (r - 1) = c α := fun α => by
        rw [Polynomial.coeff_C_mul, ← hW_deg α]
        have hlc : (W α).coeff (W α).natDegree = 1 := (hW_monic α).leadingCoeff
        rw [hlc, mul_one]
      simp_rw [hterm] at hc_top
      exact hc_top.symm
    let α₀ : Fin r := ⟨0, by omega⟩
    have hcα₀ : c α₀ = -∑ α ∈ Finset.univ.erase α₀, c α := by
      have h := Finset.add_sum_erase Finset.univ c (Finset.mem_univ α₀)
      linarith
    have hB_diff : B = ∑ α ∈ Finset.univ.erase α₀, C (c α) * (W α - W α₀) := by
      rw [hB_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ α₀), hcα₀]
      simp only [map_neg, neg_mul, Finset.sum_mul, map_sum, mul_sub, Finset.sum_sub_distrib]
      ring
    have hKB : K * B = ∑ α ∈ Finset.univ.erase α₀,
        C (c α * (u α - u α₀)) * (K * ∏ γ ∈ (Finset.univ.erase α).erase α₀, (X - C (u γ))) := by
      rw [hB_diff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
      have hW_diff : W α - W α₀ =
          C (u α - u α₀) * ∏ γ ∈ (Finset.univ.erase α).erase α₀, (X - C (u γ)) := by
        have h1 : W α = (X - C (u α₀)) * ∏ γ ∈ (Finset.univ.erase α).erase α₀, (X - C (u γ)) :=
          (Finset.mul_prod_erase (Finset.univ.erase α) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ α₀⟩)).symm
        have h2 : W α₀ = (X - C (u α)) * ∏ γ ∈ (Finset.univ.erase α).erase α₀, (X - C (u γ)) := by
          have hswap : (Finset.univ.erase α₀).erase α = (Finset.univ.erase α).erase α₀ :=
            Finset.erase_right_comm
          rw [← hswap]
          exact (Finset.mul_prod_erase (Finset.univ.erase α₀) _
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ α⟩)).symm
        rw [h1, h2]; simp [map_sub]; ring
      rw [hW_diff, map_mul]; ring
    rw [hKB, map_sum]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hne : α ≠ α₀ := (Finset.mem_erase.mp hα).1
    have hsmul : C (c α * (u α - u α₀)) *
        (K * ∏ γ ∈ (Finset.univ.erase α).erase α₀, (X - C (u γ))) =
        (c α * (u α - u α₀)) • (K * ∏ γ ∈ (Finset.univ.erase α).erase α₀, (X - C (u γ))) := by
      rw [Polynomial.smul_eq_C_mul]
    rw [hsmul, map_smul, hQ_vanish α α₀ hne, smul_zero]
  -- Step 4: Factor L through the Taylor-jet evaluation map Ev on polyLe (d - 2).
  let Idx := Σ α : Fin r, Fin (μ α - 1)
  let Ev : polyLe (d - 2) →ₗ[ℝ] (Idx → ℝ) :=
    { toFun := fun q p => (Polynomial.derivative^[p.2.val] q.1).eval (u p.1)
      map_add' := fun q₁ q₂ => by
        ext p
        have hiter : ∀ k : ℕ, Polynomial.derivative^[k] (q₁.1 + q₂.1) =
            Polynomial.derivative^[k] q₁.1 + Polynomial.derivative^[k] q₂.1 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_add]
        simp [hiter]
      map_smul' := fun c q => by
        ext p
        have hiter : ∀ k : ℕ, Polynomial.derivative^[k] (c • q.1) =
            c • Polynomial.derivative^[k] q.1 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_smul]
        simp [hiter] }
  let L_sub : polyLe (d - 2) →ₗ[ℝ] ℝ := L.comp (polyLe (d - 2)).subtype
  have hker : LinearMap.ker Ev ≤ LinearMap.ker L_sub := by
    intro q hq
    rw [LinearMap.mem_ker] at hq ⊢
    change L q.1 = 0
    have hdvd_each : ∀ α : Fin r, (X - C (u α)) ^ (μ α - 1) ∣ q.1 := by
      intro α
      refine dvd_pow_of_deriv_eval_zero fun j hj => ?_
      exact congrFun hq ⟨α, ⟨j, hj⟩⟩
    have hdvd_K : K ∣ q.1 := by
      refine Finset.prod_dvd_of_coprime ?_ (fun α _ => hdvd_each α)
      intro α _ β _ hαβ
      have hcop : IsCoprime (X - C (u α)) (X - C (u β)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hαβ (hu.injective h))))
      exact hcop.pow
    rcases hdvd_K with ⟨B, hqB⟩
    rw [hqB]
    by_cases hB0 : B = 0
    · simp [hB0]
    · have hqdeg : q.1.natDegree ≤ d - 2 := by
        have hlt := Polynomial.mem_degreeLT.mp q.2
        by_cases hq0 : q.1 = 0
        · simp [hq0]
        · rw [Polynomial.degree_eq_natDegree hq0] at hlt
          exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
      have hK_ne : K ≠ 0 := hK_monic.ne_zero
      have hmul := Polynomial.natDegree_mul hK_ne hB0
      rw [← hqB, hK_deg] at hmul
      exact hL_KB B (by omega)
  obtain ⟨ψ, hψ⟩ := linear_factor_through_ker Ev L_sub hker
  -- Express ψ in the standard basis of (Idx → ℝ).
  let coef : Idx → ℝ := fun p => ψ (Pi.single p 1)
  have hL_repr : ∀ q : Polynomial ℝ, q.natDegree ≤ d - 2 →
      L q = ∑ α : Fin r, ∑ j : Fin (μ α - 1),
        coef ⟨α, j⟩ * (Polynomial.derivative^[j.val] q).eval (u α) := by
    intro q hqdeg
    have hqmem : q ∈ polyLe (d - 2) := by
      change q ∈ Polynomial.degreeLT ℝ (d - 2 + 1)
      rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast (by omega : q.natDegree < d - 2 + 1))
    have h1 : L q = ψ (Ev ⟨q, hqmem⟩) := hψ ⟨q, hqmem⟩
    have hexp : Ev ⟨q, hqmem⟩ = ∑ p : Idx, (Ev ⟨q, hqmem⟩ p) • Pi.single p (1 : ℝ) := by
      ext p₀
      rw [Finset.sum_apply, Finset.sum_eq_single p₀]
      · simp
      · intro p _ hp; simp [Pi.single_eq_of_ne (Ne.symm hp)]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    rw [h1, hexp, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by
      simp [coef, Ev, mul_comm]
  -- Step 5: Compute D(g) factorization and evaluate L((X - C t)^(d - 2)).
  obtain ⟨_, _, _, r0, hr0_anti, hr0_pos, hg_eq⟩ := hg
  have hDg_info := proof_lem_2_3_Dg_interlace hd r0 hr0_anti hr0_pos
  rw [← hg_eq] at hDg_info
  set C₀ : ℝ := (polarDeriv d g).coeff (d - 2)
  have hC₀_ne : C₀ ≠ 0 := hDg_info.2.2.1.ne
  have hDg_fac : polarDeriv d g = C C₀ * ∏ l : Fin (d - 2), (X - C (ν l)) := by
    set Qprod : Polynomial ℝ := C C₀ * ∏ l : Fin (d - 2), (X - C (ν l))
    have hQ_deg : Qprod.natDegree = d - 2 := by
      rw [Polynomial.natDegree_C_mul hC₀_ne,
        Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    have hQ_lc : Qprod.coeff (d - 2) = C₀ := by
      rw [Polynomial.coeff_C_mul]
      set Pν : Polynomial ℝ := ∏ l : Fin (d - 2), (X - C (ν l))
      have hmon : Pν.Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
      have hdeg : Pν.natDegree = d - 2 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]; simp
      have hlc : Pν.coeff Pν.natDegree = 1 := hmon.leadingCoeff
      rw [hdeg] at hlc
      rw [hlc, mul_one]
    by_cases h0 : polarDeriv d g - Qprod = 0
    · exact sub_eq_zero.mp h0
    · exfalso
      have hle : (polarDeriv d g - Qprod).natDegree ≤ d - 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le hDg_info.1.le hQ_deg.le)
      have htop : (polarDeriv d g - Qprod).coeff (d - 2) = 0 := by
        rw [Polynomial.coeff_sub, hQ_lc, sub_self]
      have hlt : (polarDeriv d g - Qprod).natDegree < d - 2 := by
        by_contra hge
        have heq : (polarDeriv d g - Qprod).natDegree = d - 2 := by omega
        rw [← heq] at htop
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 htop
      let S : Finset ℝ := Finset.image ν Finset.univ
      have hScard : S.card = d - 2 := by
        rw [Finset.card_image_of_injective _ hν_anti.injective, Finset.card_fin]
      have hle' : S.val ≤ (polarDeriv d g - Qprod).roots := by
        rw [Multiset.le_iff_count]; intro z
        by_cases hz : z ∈ S
        · rw [Multiset.count_eq_one_of_mem S.nodup hz]
          obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hz
          have hroot : (polarDeriv d g - Qprod).eval (ν l) = 0 := by
            rw [Polynomial.eval_sub, hν_root l, zero_sub, neg_eq_zero,
              Polynomial.eval_mul, Polynomial.eval_prod]
            rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp), mul_zero]
          exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_pos.mpr
            ((Polynomial.mem_roots h0).mpr hroot)).ne'
        · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
      have h1 := Multiset.card_le_card hle'
      have h2 := Polynomial.card_roots' (polarDeriv d g - Qprod)
      change S.card ≤ (polarDeriv d g - Qprod).roots.card at h1; omega
  have hL_pow : ∀ t : ℝ,
      L ((X - C t) ^ (d - 2)) = C₀ * ∏ l : Fin (d - 2), (ξ + ν l * t) := by
    intro t
    have hnorm_pow : ∀ k ≤ d - 2,
        normCoeff (d - 2) ((X - C t) ^ (d - 2)) k = (-t) ^ k := by
      intro k hk
      unfold normCoeff
      rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff]
      have hterm_bin : ∀ j : ℕ,
          (X ^ j * (-C t) ^ (d - 2 - j) * ((Nat.choose (d - 2) j : ℕ) : Polynomial ℝ)).coeff (d - 2 - k) =
          if d - 2 - k = j then (-t) ^ (d - 2 - j) * (Nat.choose (d - 2) j : ℝ) else 0 := by
        intro j
        have hrew : (X ^ j * (-C t) ^ (d - 2 - j) * ((Nat.choose (d - 2) j : ℕ) : Polynomial ℝ)) =
            C ((-t) ^ (d - 2 - j) * (Nat.choose (d - 2) j : ℝ)) * X ^ j := by
          rw [map_mul, map_pow, map_neg, map_natCast]; ring
        rw [hrew, Polynomial.coeff_C_mul_X_pow]
      simp_rw [hterm_bin]
      rw [Finset.sum_eq_single (d - 2 - k)]
      · have hsub : d - 2 - (d - 2 - k) = k := Nat.sub_sub_self hk
        have hch : Nat.choose (d - 2) (d - 2 - k) = Nat.choose (d - 2) k := by
          rw [← Nat.choose_symm hk]
        have hpos : (Nat.choose (d - 2) k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
        rw [ite_eq_left rfl, hsub, hch]
        field_simp [hpos]
      · intro j _ hjk; exact ite_eq_right (Ne.symm hjk)
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hLHS_sum : L ((X - C t) ^ (d - 2)) =
        ∑ k ∈ Finset.range (d - 2 + 1),
          (polarDeriv d g).coeff (d - 2 - k) * (-t) ^ k * ξ ^ (d - 2 - k) := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, szegoComp, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        hnorm_pow k hkd]
      unfold normCoeff
      have hpos : (Nat.choose (d - 2) k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
      field_simp [hpos]
    rw [hLHS_sum]
    by_cases ht0 : t = 0
    · subst ht0
      rw [Finset.sum_eq_single 0]
      · simp [C₀, Finset.prod_const]
      · intro k _ hk0; simp [zero_pow hk0]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
    · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht0
      have hev_dg : (-t) ^ (d - 2) * (polarDeriv d g).eval (ξ / (-t)) =
          ∑ k ∈ Finset.range (d - 2 + 1),
            (polarDeriv d g).coeff (d - 2 - k) * (-t) ^ k * ξ ^ (d - 2 - k) := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hDg_info.1.le), Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => d - 2 - j) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
        · intro j₁ hj₁ j₂ hj₂ h
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
        · intro k hk
          have := Finset.mem_range.mp hk
          exact ⟨d - 2 - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          have hjd : j ≤ d - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Nat.sub_sub_self hjd, div_pow]
          have hsplit : (-t) ^ (d - 2) = (-t) ^ (d - 2 - j) * (-t) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjd]
          rw [hsplit]
          field_simp [pow_ne_zero j hnt]
      rw [← hev_dg, hDg_fac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hpow_prod : (-t) ^ (d - 2) = ∏ _l : Fin (d - 2), (-t) := by
        rw [Finset.prod_const, Finset.card_fin]
      rw [← mul_assoc, mul_comm ((-t) ^ (d - 2)) C₀, mul_assoc, hpow_prod, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hnt]
      ring
  -- Step 6: Define Pα and verify degree bounds and polynomial identity!
  let Pα : Fin r → Polynomial ℝ := fun α =>
    C C₀⁻¹ * ∑ j : Fin (μ α - 1),
      C (coef ⟨α, j⟩ * (((d - 2).descFactorial j.val : ℕ) : ℝ) * (-1 : ℝ) ^ (d - 2 - j.val)) *
        (X - C (u α)) ^ (μ α - 2 - j.val)
  refine ⟨Pα, ?_, ?_, ?_⟩
  · intro α hμα
    have hempty : IsEmpty (Fin (μ α - 1)) := by
      have h0 : μ α - 1 = 0 := by omega
      rw [h0]; infer_instance
    simp [Pα, Finset.univ_eq_empty]
  · intro α hμα
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
      mul_one]
    omega
  · -- Verify polynomial equality by evaluating at every t : ℝ.
    have heval : ∀ t : ℝ,
        (∏ l : Fin (d - 2), (C ξ + C (ν l) * X)).eval t =
        (∑ α : Fin r, Pα α * (X - C (u α)) ^ (d - μ α)).eval t := by
      intro t
      have hdeg_pow : ((X - C t) ^ (d - 2)).natDegree ≤ d - 2 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hL1 := hL_pow t
      have hL2 := hL_repr ((X - C t) ^ (d - 2)) hdeg_pow
      rw [hL1] at hL2
      have hdiv := congrArg (fun z => C₀⁻¹ * z) hL2
      rw [inv_mul_cancel_left₀ hC₀_ne] at hdiv
      rw [Polynomial.eval_prod]
      have hLHS : ∏ l : Fin (d - 2), (C ξ + C (ν l) * X).eval t =
          ∏ l : Fin (d - 2), (ξ + ν l * t) :=
        Finset.prod_congr rfl fun l _ => by simp
      rw [hLHS, hdiv, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Pα, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Finset.sum_mul, mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [deriv_iter_X_sub_C_pow t j.val (d - 2), Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hμα_le_d : μ α ≤ d := by
        have := Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
        omega
      have hj_le : j.val ≤ μ α - 2 := by have := j.isLt; omega
      have hsplit : (u α - t) ^ (d - 2 - j.val) =
          (-1 : ℝ) ^ (d - 2 - j.val) * ((t - u α) ^ (μ α - 2 - j.val) * (t - u α) ^ (d - μ α)) := by
        rw [← pow_add, show μ α - 2 - j.val + (d - μ α) = d - 2 - j.val by omega,
          ← mul_pow]
        congr 1; ring
      rw [hsplit]
    by_contra hne
    set D := (∏ l : Fin (d - 2), (C ξ + C (ν l) * X)) -
      ∑ α : Fin r, Pα α * (X - C (u α)) ^ (d - μ α)
    have hDne : D ≠ 0 := sub_ne_zero.mpr hne
    let S : Finset ℝ := Finset.image (fun m : Fin (D.natDegree + 1) => (m.val : ℝ)) Finset.univ
    have hScard : S.card = D.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (Nat.cast_injective h)),
        Finset.card_fin]
    have hle : S.val ≤ D.roots := by
      rw [Multiset.le_iff_count]; intro z
      by_cases hz : z ∈ S
      · rw [Multiset.count_eq_one_of_mem S.nodup hz]
        exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_pos.mpr
          ((Polynomial.mem_roots hDne).mpr (by simp [D, heval z]))).ne'
      · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
    have h1 := Multiset.card_le_card hle
    have h2 := Polynomial.card_roots' D
    change S.card ≤ D.roots.card at h1; omega

/-! ### Section 4: Proposition 3.3 (`ℝℙ^1` Möbius–Rolle Elimination & 2-Block Reduction) -/

private lemma coeffRev_add (m : ℕ) (p q : Polynomial ℝ) :
    coeffRev m (p + q) = coeffRev m p + coeffRev m q := by
  unfold coeffRev
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_add, map_add, add_mul]

private lemma coeffRev_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → Polynomial ℝ) :
    coeffRev m (∑ i ∈ s, f i) = ∑ i ∈ s, coeffRev m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold coeffRev; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeffRev_add, ih, Finset.sum_insert ha]

private lemma coeffRev_mul {a b : ℕ} {p q : Polynomial ℝ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    coeffRev (a + b) (p * q) = coeffRev a p * coeffRev b q := by
  have hev : ∀ u : ℝ, u ≠ 0 →
      (coeffRev (a + b) (p * q)).eval u = (coeffRev a p * coeffRev b q).eval u := by
    intro u hu
    rw [Polynomial.eval_mul, coeffRev_eval (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hp hq)) hu,
      coeffRev_eval hp hu, coeffRev_eval hq hu, Polynomial.eval_mul, pow_add]
    ring
  by_contra hne
  set D := coeffRev (a + b) (p * q) - coeffRev a p * coeffRev b q
  have hDne : D ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℝ := Finset.image (fun m : Fin (D.natDegree + 1) => ((m.val : ℝ) + 1)) Finset.univ
  have hScard : S.card = D.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (Nat.cast_injective (add_right_cancel h))),
      Finset.card_fin]
  have hle : S.val ≤ D.roots := by
    rw [Multiset.le_iff_count]; intro z
    by_cases hz : z ∈ S
    · rw [Multiset.count_eq_one_of_mem S.nodup hz]
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
      have hpos : (m.val : ℝ) + 1 ≠ 0 := by positivity
      exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_pos.mpr
        ((Polynomial.mem_roots hDne).mpr (by simp [D, hev _ hpos]))).ne'
    · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
  have h1 := Multiset.card_le_card hle
  have h2 := Polynomial.card_roots' D
  change S.card ≤ D.roots.card at h1; omega

private lemma coeffRev_X_add_C_pow (c : ℝ) (n : ℕ) :
    coeffRev n ((X + C c) ^ n) = (1 + C c * X) ^ n := by
  induction n with
  | zero => unfold coeffRev; simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h1 : ((X + C c : Polynomial ℝ) ^ n).natDegree ≤ n :=
      le_trans Polynomial.natDegree_pow_le (by simp)
    have h2 : (X + C c : Polynomial ℝ).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    rw [coeffRev_mul h1 h2, ih]
    congr 1
    unfold coeffRev
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp

private lemma coeffRev_mul_X_pow {a b : ℕ} {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ a) :
    coeffRev (a + b) (Q * X ^ b) = coeffRev a Q := by
  have hX : (X ^ b : Polynomial ℝ).natDegree ≤ b := by simp
  rw [coeffRev_mul hQ hX]
  have hrevX : coeffRev b (X ^ b) = 1 := by
    unfold coeffRev
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      have hkb := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega), map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ b)) h
  rw [hrevX, mul_one]

private lemma coeffRev_nodup_degree {m : ℕ} {F : Polynomial ℝ}
    (hFne : F ≠ 0) (hFdeg : F.natDegree ≤ m) (hFdeg_lo : m ≤ F.natDegree + 1)
    (hFR : IsRealRooted F) (hFnd : F.roots.Nodup) :
    let H := coeffRev m F
    H ≠ 0 ∧ H.natDegree ≤ m ∧ m ≤ H.natDegree + 1 ∧ IsRealRooted H ∧ H.roots.Nodup := by
  intro H
  have hHne : H ≠ 0 := mt (coeffRev_eq_zero_iff hFdeg).mp hFne
  have hHdeg : H.natDegree ≤ m := coeffRev_natDegree_le m F
  have hHR : IsRealRooted H := (isRealRooted_coeffRev hFdeg).mpr hFR
  -- Compute H.natDegree directly from F.coeff 0 and F.coeff 1!
  have hHdeg_lo : m ≤ H.natDegree + 1 := by
    by_cases hc0 : F.coeff 0 ≠ 0
    · have htop : H.coeff m ≠ 0 := by rwa [coeffRev_coeff m F m, ite_eq_left le_rfl, Nat.sub_self]
      have hle := Polynomial.le_natDegree_of_ne_zero htop
      omega
    · push Not at hc0
      by_cases hm0 : m = 0
      · omega
      · -- Since F.eval 0 = 0 and F.roots.Nodup, 0 is a simple root, so F.coeff 1 ≠ 0!
        have hc1 : F.coeff 1 ≠ 0 := by
          intro h1
          have hdvd : (X - C (0 : ℝ)) ^ 2 ∣ F := by
            refine dvd_pow_of_deriv_eval_zero fun j hj => ?_
            rcases j with _ | _ | j'
            · simp only [Function.iterate_zero, id_eq, ← Polynomial.coeff_zero_eq_eval_zero]; exact hc0
            · rw [Function.iterate_one, ← Polynomial.coeff_zero_eq_eval_zero,
                Polynomial.coeff_derivative]
              simpa using h1
            · omega
          have hmult : 2 ≤ F.rootMultiplicity 0 := (Polynomial.le_rootMultiplicity_iff hFne).mpr hdvd
          have hcnt : F.roots.count 0 ≤ 1 := Multiset.nodup_iff_count_le_one.mp hFnd 0
          rw [Polynomial.count_roots] at hcnt; omega
        have htop : H.coeff (m - 1) ≠ 0 := by
          rw [coeffRev_coeff m F (m - 1), ite_eq_left (Nat.sub_le m 1), show m - (m - 1) = 1 by omega]
          exact hc1
        have hle := Polynomial.le_natDegree_of_ne_zero htop
        omega
  -- Prove H.roots.Nodup by showing H.roots.toFinset.card ≥ H.natDegree!
  have hHnd : H.roots.Nodup := by
    have hnz_roots : ∀ r ∈ F.roots.toFinset, r ≠ 0 → H.eval r⁻¹ = 0 := by
      intro r hr hr0
      have hFr : F.eval r = 0 := (Polynomial.mem_roots hFne).mp (Multiset.mem_toFinset.mp hr)
      rw [coeffRev_eval hFdeg (inv_ne_zero hr0), one_div, inv_inv, hFr, mul_zero]
    let S0 : Finset ℝ := (F.roots.toFinset.erase 0).image (fun r => r⁻¹)
    have hS0_card : S0.card = (F.roots.toFinset.erase 0).card :=
      Finset.card_image_of_injective _ inv_injective
    have hS0_sub : S0 ⊆ H.roots.toFinset := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      have ⟨hr0, hrF⟩ := Finset.mem_erase.mp hr
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hHne).mpr (hnz_roots r hrF hr0))
    have hS0_no0 : (0 : ℝ) ∉ S0 := by
      intro h0
      obtain ⟨r, hr, hinv⟩ := Finset.mem_image.mp h0
      exact (Finset.mem_erase.mp hr).1 (inv_eq_zero.mp hinv)
    have hF_toFinset : F.roots.toFinset.card = F.natDegree := by
      rw [Multiset.toFinset_card_of_nodup hFnd, isRealRooted_iff_card_roots.mp hFR]
    have hH_card : H.roots.card = H.natDegree := isRealRooted_iff_card_roots.mp hHR
    -- Compare H.natDegree with S0.card (+1 if 0 is a root of H)!
    have h0_in_F_iff : (0 : ℝ) ∈ F.roots.toFinset ↔ F.coeff 0 = 0 := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hFne, Polynomial.IsRoot.def,
        ← Polynomial.coeff_zero_eq_eval_zero]
    have h0_in_H_iff : (0 : ℝ) ∈ H.roots.toFinset ↔ F.natDegree < m := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hHne, Polynomial.IsRoot.def,
        ← Polynomial.coeff_zero_eq_eval_zero,
        coeffRev_coeff m F 0, ite_eq_left (Nat.zero_le m), Nat.sub_zero]
      constructor
      · intro hm0
        by_contra hge
        have heq : F.natDegree = m := by omega
        rw [← heq] at hm0
        exact Polynomial.leadingCoeff_ne_zero.mpr hFne hm0
      · intro hlt; exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    have hHdeg_exact : H.natDegree ≤ (if F.coeff 0 = 0 then m - 1 else m) := by
      by_cases hc0 : F.coeff 0 = 0
      · rw [ite_eq_left hc0]
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        by_cases hkm : k ≤ m
        · have hkm_eq : k = m := by omega
          rw [hkm_eq, coeffRev_coeff m F m, ite_eq_left le_rfl, Nat.sub_self, hc0]
        · rw [coeffRev_coeff m F k, ite_eq_right hkm]
      · rw [ite_eq_right hc0]; exact hHdeg
    have htoFinset_ge : H.natDegree ≤ H.roots.toFinset.card := by
      by_cases h0H : (0 : ℝ) ∈ H.roots.toFinset
      · have hsub : insert (0 : ℝ) S0 ⊆ H.roots.toFinset := Finset.insert_subset h0H hS0_sub
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hS0_no0, hS0_card] at hle
        have hFlt : F.natDegree < m := h0_in_H_iff.mp h0H
        by_cases hc0 : F.coeff 0 = 0
        · rw [Finset.card_erase_of_mem (h0_in_F_iff.mpr hc0), hF_toFinset] at hle
          rw [ite_eq_left hc0] at hHdeg_exact
          omega
        · rw [Finset.erase_eq_of_notMem (mt h0_in_F_iff.mp hc0), hF_toFinset] at hle
          omega
      · have hle := Finset.card_le_card hS0_sub
        rw [hS0_card] at hle
        have hFge : ¬ (F.natDegree < m) := mt h0_in_H_iff.mpr h0H
        by_cases hc0 : F.coeff 0 = 0
        · rw [Finset.card_erase_of_mem (h0_in_F_iff.mpr hc0), hF_toFinset] at hle
          rw [ite_eq_left hc0] at hHdeg_exact
          omega
        · rw [Finset.erase_eq_of_notMem (mt h0_in_F_iff.mp hc0), hF_toFinset] at hle
          omega
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    exact le_antisymm (Multiset.toFinset_card_le _) (by omega)
  exact ⟨hHne, hHdeg, hHdeg_lo, hHR, hHnd⟩

private lemma deriv_iter_mul_pow (P : Polynomial ℝ) (v : ℝ) :
    ∀ (s n : ℕ), s ≤ n →
      ∃ P' : Polynomial ℝ, P'.natDegree ≤ P.natDegree ∧
        Polynomial.derivative^[s] (P * (X - C v) ^ n) = P' * (X - C v) ^ (n - s) := by
  intro s
  induction s with
  | zero => intro n _; exact ⟨P, le_rfl, by simp⟩
  | succ s ih =>
    intro n hsn
    obtain ⟨P₁, hP₁deg, hP₁eq⟩ := ih n (by omega)
    rw [Function.iterate_succ_apply', hP₁eq, Polynomial.derivative_mul, Polynomial.derivative_pow,
      show (X - C v : Polynomial ℝ).derivative = 1 by simp, mul_one]
    refine ⟨P₁.derivative * (X - C v) + C ((n - s : ℕ) : ℝ) * P₁, ?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · by_cases hP₁' : P₁.derivative = 0
        · simp [hP₁']
        · have hdeg1 : P₁.derivative.natDegree ≤ P₁.natDegree - 1 :=
            Polynomial.natDegree_derivative_le P₁
          have hP₁_pos : 1 ≤ P₁.natDegree := by
            by_contra hlt
            have h0 : P₁.natDegree = 0 := by omega
            have := Polynomial.eq_C_of_natDegree_eq_zero h0
            rw [this, Polynomial.derivative_C] at hP₁'
            exact hP₁' rfl
          refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_X_sub_C]; omega
      · exact le_trans Polynomial.natDegree_mul_le (by simp [hP₁deg])
    · have hsub : n - s = (n - (s + 1)) + 1 := by omega
      have hpow : (X - C v : Polynomial ℝ) ^ (n - s) =
          (X - C v) * (X - C v) ^ (n - (s + 1)) := by
        rw [hsub, pow_succ']
      rw [hpow, show n - s - 1 = n - (s + 1) by omega]
      ring

private lemma deriv_preserves_real_nodup {f : Polynomial ℝ}
    (hfR : IsRealRooted f) (hfnd : f.roots.Nodup) (hdeg : 1 ≤ f.natDegree) :
    f.derivative ≠ 0 ∧ f.derivative.natDegree = f.natDegree - 1 ∧
    IsRealRooted f.derivative ∧ f.derivative.roots.Nodup := by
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
      have : ((f.natDegree - 1 + 1 : ℕ) : ℝ) = (f.natDegree : ℝ) := by
        rw [Nat.sub_add_cancel hdeg]
      simpa using this
    rw [hcast] at hcoeff
    exact mul_ne_zero hlc hmul hcoeff
  -- Order the `f.natDegree` distinct roots of `f` strictly increasingly.
  have hcard : f.roots.toFinset.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hfnd, isRealRooted_iff_card_roots.mp hfR]
  let emb := f.roots.toFinset.orderEmbOfFin hcard
  have hstrict : StrictMono emb := emb.strictMono
  have hroots : ∀ i : Fin f.natDegree, f.eval (emb i) = 0 := fun i =>
    (Polynomial.mem_roots hfne).mp (Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hcard i))
  obtain ⟨v, hv_mono, hv_roots, _⟩ := rolle_distinct_roots f emb hstrict hroots
  let S : Finset ℝ := Finset.image v Finset.univ
  have hScard : S.card = f.natDegree - 1 := by
    rw [Finset.card_image_of_injective _ hv_mono.injective, Finset.card_fin]
  have hS_sub : S ⊆ f.derivative.roots.toFinset := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd_ne).mpr (hv_roots j))
  have h1 : f.natDegree - 1 ≤ f.derivative.roots.toFinset.card :=
    hScard ▸ Finset.card_le_card hS_sub
  have h2 : f.derivative.roots.toFinset.card ≤ f.derivative.roots.card :=
    Multiset.toFinset_card_le _
  have h3 : f.derivative.roots.card ≤ f.derivative.natDegree := Polynomial.card_roots' _
  have hcard_eq : f.derivative.roots.card = f.derivative.natDegree := by omega
  have htoF_eq : f.derivative.roots.toFinset.card = f.derivative.roots.card := by omega
  exact ⟨hd_ne, hd_deg, isRealRooted_iff_card_roots.mpr hcard_eq,
    Multiset.toFinset_card_eq_card_iff_nodup.mp htoF_eq⟩

private lemma deriv_iter_preserves_real_nodup {f : Polynomial ℝ}
    (hfne : f ≠ 0) (hfR : IsRealRooted f) (hfnd : f.roots.Nodup) :
    ∀ s ≤ f.natDegree,
      Polynomial.derivative^[s] f ≠ 0 ∧
      (Polynomial.derivative^[s] f).natDegree = f.natDegree - s ∧
      IsRealRooted (Polynomial.derivative^[s] f) ∧
      (Polynomial.derivative^[s] f).roots.Nodup := by
  intro s
  induction s with
  | zero => intro _; exact ⟨hfne, by simp, hfR, hfnd⟩
  | succ s ih =>
    intro hs
    obtain ⟨hne1, hdeg1, hR1, hnd1⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨hne2, hdeg2, hR2, hnd2⟩ := deriv_preserves_real_nodup hR1 hnd1 (by omega)
    exact ⟨hne2, by omega, hR2, hnd2⟩

private lemma rp1_rolle_induction :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (E : ℕ) (u : Fin k → ℝ) (_ : Function.Injective u)
        (μ : Fin k → ℕ) (_ : ∀ α, 2 ≤ μ α) (_ : ∑ α, μ α ≤ E)
        (Pα : Fin k → Polynomial ℝ) (_ : ∀ α, (Pα α).natDegree ≤ μ α - 2)
        (H : Polynomial ℝ),
        H = ∑ α : Fin k, Pα α * (X - C (u α)) ^ (E - μ α) →
        H ≠ 0 → H.natDegree ≤ E - 2 → E - 2 ≤ H.natDegree + 1 →
        IsRealRooted H → H.roots.Nodup →
        (E - ∑ α, μ α) + (k - 1) ≤ 1 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    rcases k with _ | k'
    · -- Base case: k + 1 = 1
      intro _ E u hu μ hμ hsum Pα hPα H hHeq hHne hHdeg hHdeg_lo hHR hHnd
      have hH_eq : H = Pα 0 * (X - C (u 0)) ^ (E - μ 0) := by simpa using hHeq
      have hdvd : (X - C (u 0)) ^ (E - μ 0) ∣ H := ⟨Pα 0, by rw [hH_eq, mul_comm]⟩
      have hmult : E - μ 0 ≤ H.rootMultiplicity (u 0) :=
        (Polynomial.le_rootMultiplicity_iff hHne).mpr hdvd
      have hcnt : H.roots.count (u 0) ≤ 1 := Multiset.nodup_iff_count_le_one.mp hHnd (u 0)
      rw [Polynomial.count_roots] at hcnt
      have hsum1 : ∑ α : Fin 1, μ α = μ 0 := Fin.sum_univ_one μ
      rw [hsum1]
      omega
    · -- Inductive step: k' + 2 → k' + 1
      intro _ E u hu μ hμ hsum Pα hPα H hHeq hHne hHdeg hHdeg_lo hHR hHnd
      let k1 : ℕ := k' + 1
      let last : Fin (k1 + 1) := Fin.last k1
      let w : ℝ := u last
      let m : ℕ := μ last
      have hm2 : 2 ≤ m := hμ last
      have hsum' : ∑ α : Fin (k1 + 1), μ α ≤ E := hsum
      have hsum_split : ∑ α : Fin (k1 + 1), μ α = (∑ α : Fin k1, μ α.castSucc) + m :=
        Fin.sum_univ_castSucc μ
      have hsum_prev_ge : 2 ≤ ∑ α : Fin k1, μ α.castSucc := by
        have h0 : (⟨0, by omega⟩ : Fin k1) ∈ Finset.univ := Finset.mem_univ _
        have hle := Finset.single_le_sum (f := fun α : Fin k1 => μ α.castSucc)
          (fun _ _ => Nat.zero_le _) h0
        exact le_trans (hμ _) hle
      have hEm_ge : 2 ≤ E - m := by omega
      let E' : ℕ := E - (m - 1)
      -- Step A: Shift by w and apply coeffRev (E - 2).
      let F : Polynomial ℝ := H.comp (X + C w)
      have hF_ne : F ≠ 0 := by
        intro h0
        have h1 := congrArg (fun q => q.comp (X - C w)) h0
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at h1
        exact hHne h1
      have hF_deg : F.natDegree = H.natDegree := by
        have h1 : (X + C w : Polynomial ℝ).natDegree = 1 := Polynomial.natDegree_X_add_C w
        rw [Polynomial.natDegree_comp, h1, mul_one]
      have hF_R : IsRealRooted F := by
        have h := (isRealRooted_comp_linear (p := H) (a := 1) (b := w) one_ne_zero).mpr hHR
        simpa [F] using h
      have hF_nd : F.roots.Nodup := by
        let S : Finset ℝ := H.roots.toFinset.image (fun r => r - w)
        have hScard : S.card = H.natDegree := by
          rw [Finset.card_image_of_injective _ (fun a b h => by linarith),
            Multiset.toFinset_card_of_nodup hHnd, isRealRooted_iff_card_roots.mp hHR]
        have hS_sub : S ⊆ F.roots.toFinset := by
          intro z hz
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
          have hHr : H.eval r = 0 := (Polynomial.mem_roots hHne).mp (Multiset.mem_toFinset.mp hr)
          refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF_ne).mpr ?_)
          simp [F, Polynomial.eval_comp, hHr]
        have h1 : F.natDegree ≤ F.roots.toFinset.card := by
          rw [hF_deg, ← hScard]; exact Finset.card_le_card hS_sub
        have h2 : F.roots.toFinset.card ≤ F.roots.card := Multiset.toFinset_card_le _
        have h3 : F.roots.card ≤ F.natDegree := Polynomial.card_roots' F
        exact Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
      let Htilde : Polynomial ℝ := coeffRev (E - 2) F
      obtain ⟨hHt_ne, hHt_deg, hHt_deg_lo, hHt_R, hHt_nd⟩ :=
        coeffRev_nodup_degree (m := E - 2) hF_ne (by omega) (by omega) hF_R hF_nd
      -- Step B: Expand Htilde term by term and differentiate m - 1 times.
      have hHt_expand : Htilde =
          (∑ α : Fin k1,
            (coeffRev (μ α.castSucc - 2) ((Pα α.castSucc).comp (X + C w)) *
              C ((w - u α.castSucc) ^ (E - μ α.castSucc))) *
              (X - C (-(w - u α.castSucc)⁻¹)) ^ (E - μ α.castSucc)) +
          coeffRev (m - 2) ((Pα last).comp (X + C w)) := by
        have hF_sum : F =
            (∑ α : Fin k1,
              (Pα α.castSucc).comp (X + C w) *
                (X + C (w - u α.castSucc)) ^ (E - μ α.castSucc)) +
            (Pα last).comp (X + C w) * X ^ (E - m) := by
          have h1 : F = (∑ α : Fin (k1 + 1), Pα α * (X - C (u α)) ^ (E - μ α)).comp (X + C w) := by
            rw [← hHeq]
          rw [h1, Fin.sum_univ_castSucc, Polynomial.add_comp, Polynomial.sum_comp]
          congr 1
          · refine Finset.sum_congr rfl fun α _ => ?_
            rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
              Polynomial.C_comp]
            congr 2; simp only [map_sub]; ring
          · rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
              Polynomial.C_comp]
            simp only [last, w, m, add_sub_cancel_right]
        rw [show Htilde = coeffRev (E - 2) F from rfl, hF_sum, coeffRev_add, coeffRev_sum]
        congr 1
        · refine Finset.sum_congr rfl fun α _ => ?_
          have hμα2 : 2 ≤ μ α.castSucc := hμ α.castSucc
          have hμα_le : μ α.castSucc ≤ E := by
            have := Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ α.castSucc)
            omega
          have hPdeg : ((Pα α.castSucc).comp (X + C w)).natDegree ≤ μ α.castSucc - 2 := by
            rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
            exact hPα α.castSucc
          have hXdeg : ((X + C (w - u α.castSucc)) ^ (E - μ α.castSucc)).natDegree ≤
              E - μ α.castSucc := by
            have hd1 : (X + C (w - u α.castSucc) : Polynomial ℝ).natDegree ≤ 1 :=
              le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
            exact le_trans Polynomial.natDegree_pow_le
              (by simpa using Nat.mul_le_mul_left _ hd1)
          have hadd : (μ α.castSucc - 2) + (E - μ α.castSucc) = E - 2 := by omega
          rw [← hadd, coeffRev_mul hPdeg hXdeg, coeffRev_X_add_C_pow]
          have hδ_ne : w - u α.castSucc ≠ 0 := by
            intro h0
            have heq : last = α.castSucc := hu (by linarith)
            exact Fin.castSucc_ne_last α heq.symm
          have hfac_lin : (1 + C (w - u α.castSucc) * X : Polynomial ℝ) =
              C (w - u α.castSucc) * (X - C (-(w - u α.castSucc)⁻¹)) := by
            rw [mul_sub, ← map_mul, mul_neg, mul_inv_cancel₀ hδ_ne, map_neg, map_one,
              sub_neg_eq_add, add_comm]
          rw [hfac_lin, mul_pow, ← map_pow]; ring
        · have hPdeg : ((Pα last).comp (X + C w)).natDegree ≤ m - 2 := by
            rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
            exact hPα last
          have hadd : (m - 2) + (E - m) = E - 2 := by omega
          rw [← hadd, coeffRev_mul_X_pow hPdeg]
      -- Differentiate m - 1 times!
      have hderiv_add : ∀ (s : ℕ) (p q : Polynomial ℝ),
          Polynomial.derivative^[s] (p + q) =
            Polynomial.derivative^[s] p + Polynomial.derivative^[s] q := by
        intro s; induction s with
        | zero => intro p q; rfl
        | succ s ih =>
          intro p q; simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_add]
      have hderiv_sum : ∀ (t : Finset (Fin k1)) (s : ℕ) (f : Fin k1 → Polynomial ℝ),
          Polynomial.derivative^[s] (∑ i ∈ t, f i) = ∑ i ∈ t, Polynomial.derivative^[s] (f i) := by
        intro t s f; classical
        induction t using Finset.induction_on with
        | empty =>
          induction s with
          | zero => simp
          | succ s _ => simp [Function.iterate_succ_apply']
        | insert a t ha ih => rw [Finset.sum_insert ha, hderiv_add, ih, Finset.sum_insert ha]
      have hQ_zero : Polynomial.derivative^[m - 1] (coeffRev (m - 2) ((Pα last).comp (X + C w))) = 0 := by
        have hdegQ : (coeffRev (m - 2) ((Pα last).comp (X + C w))).natDegree < m - 1 := by
          have := coeffRev_natDegree_le (m - 2) ((Pα last).comp (X + C w)); omega
        exact Polynomial.iterate_derivative_eq_zero hdegQ
      let v : Fin k1 → ℝ := fun α => -(w - u α.castSucc)⁻¹
      have hv_inj : Function.Injective v := by
        intro α₁ α₂ h
        have h1 : w - u α₁.castSucc = w - u α₂.castSucc :=
          inv_injective (neg_injective h)
        exact Fin.castSucc_injective k1 (hu (by linarith))
      have hex_P' : ∀ α : Fin k1,
          ∃ P' : Polynomial ℝ, P'.natDegree ≤ μ α.castSucc - 2 ∧
            Polynomial.derivative^[m - 1]
              ((coeffRev (μ α.castSucc - 2) ((Pα α.castSucc).comp (X + C w)) *
                C ((w - u α.castSucc) ^ (E - μ α.castSucc))) *
                (X - C (v α)) ^ (E - μ α.castSucc)) =
            P' * (X - C (v α)) ^ (E' - μ α.castSucc) := by
        intro α
        have hle_exp : m - 1 ≤ E - μ α.castSucc := by
          have h1 := Finset.single_le_sum (f := fun β : Fin k1 => μ β.castSucc)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
          omega
        obtain ⟨P', hP'deg, hP'eq⟩ :=
          deriv_iter_mul_pow
            (coeffRev (μ α.castSucc - 2) ((Pα α.castSucc).comp (X + C w)) *
              C ((w - u α.castSucc) ^ (E - μ α.castSucc)))
            (v α) (m - 1) (E - μ α.castSucc) hle_exp
        refine ⟨P', ?_, ?_⟩
        · exact le_trans hP'deg (le_trans Polynomial.natDegree_mul_le
            (by simp [coeffRev_natDegree_le]))
        · rw [show E - μ α.castSucc - (m - 1) = E' - μ α.castSucc by omega] at hP'eq
          exact hP'eq
      choose P' hP'_deg hP'_eq using hex_P'
      have hH'_eq : Polynomial.derivative^[m - 1] Htilde =
          ∑ α : Fin k1, P' α * (X - C (v α)) ^ (E' - μ α.castSucc) := by
        rw [hHt_expand, hderiv_add, hQ_zero, add_zero, hderiv_sum Finset.univ (m - 1)]
        exact Finset.sum_congr rfl fun α _ => hP'_eq α
      have hHt_deg' : Htilde.natDegree ≤ E - 2 := hHt_deg
      have hHt_deg_lo' : E - 2 ≤ Htilde.natDegree + 1 := hHt_deg_lo
      have hm1_le : m - 1 ≤ Htilde.natDegree := by omega
      obtain ⟨hH'ne, hH'deg, hH'R, hH'nd⟩ :=
        deriv_iter_preserves_real_nodup hHt_ne hHt_R hHt_nd (m - 1) hm1_le
      have hH'deg' : (Polynomial.derivative^[m - 1] Htilde).natDegree = Htilde.natDegree - (m - 1) :=
        hH'deg
      have hsum_k1 : ∑ α : Fin (k' + 1), μ α.castSucc ≤ E' := by
        change ∑ α : Fin k1, μ α.castSucc ≤ E - (m - 1); omega
      have hH'deg_le : (Polynomial.derivative^[m - 1] Htilde).natDegree ≤ E' - 2 := by
        change (Polynomial.derivative^[m - 1] Htilde).natDegree ≤ E - (m - 1) - 2; omega
      have hH'deg_lo : E' - 2 ≤ (Polynomial.derivative^[m - 1] Htilde).natDegree + 1 := by
        change E - (m - 1) - 2 ≤ (Polynomial.derivative^[m - 1] Htilde).natDegree + 1; omega
      have hres := ih (by omega : 1 ≤ k' + 1) E' v hv_inj (fun α => μ α.castSucc)
        (fun α => hμ α.castSucc) hsum_k1 P' hP'_deg (Polynomial.derivative^[m - 1] Htilde)
        hH'_eq hH'ne hH'deg_le hH'deg_lo hH'R hH'nd
      change (E - (m - 1) - ∑ α : Fin k1, μ α.castSucc) + (k' + 1 - 1) ≤ 1 at hres
      change (E - ∑ α : Fin (k1 + 1), μ α) + (k' + 1) ≤ 1
      omega

private lemma prod_multiset_map_eq_toFinset_pow (s : Multiset ℝ) (f : ℝ → Polynomial ℝ) :
    (s.map f).prod = ∏ a ∈ s.toFinset, f a ^ s.count a := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hlhs : ∏ b ∈ s.toFinset, f b ^ s.count b =
          f a ^ s.count a * ∏ b ∈ s.toFinset.erase a, f b ^ s.count b :=
        (Finset.mul_prod_erase s.toFinset (fun b => f b ^ s.count b) ha).symm
      have hrhs : ∏ b ∈ s.toFinset, f b ^ (a ::ₘ s).count b =
          f a ^ (a ::ₘ s).count a * ∏ b ∈ s.toFinset.erase a, f b ^ (a ::ₘ s).count b :=
        (Finset.mul_prod_erase s.toFinset (fun b => f b ^ (a ::ₘ s).count b) ha).symm
      rw [hlhs, hrhs, Multiset.count_cons_self, pow_succ', ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun b hb => ?_
      rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hb).1]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha), zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      rw [Multiset.count_cons_of_ne hba]

/-- Proposition 3.3: All-`d` `ℝℙ^1` Möbius–Rolle obstruction and forced `2`-block reduction. -/
theorem proof_prop_3_3_rp1_rolle
    {d : ℕ} (hd : 3 ≤ d) :
    (∀ {k : ℕ} (_ : 1 ≤ k) (u : Fin k → ℝ) (_ : StrictMono u)
      (μ : Fin k → ℕ) (_ : ∀ α, 2 ≤ μ α) (_ : ∑ α, μ α ≤ d)
      (Pα : Fin k → Polynomial ℝ) (_ : ∀ α, (Pα α).natDegree ≤ μ α - 2),
      let M := ∑ α : Fin k, Pα α * (Polynomial.X - Polynomial.C (u α)) ^ (d - μ α)
      M ≠ 0 → M.natDegree = d - 2 → IsRealRooted M → M.roots.Nodup →
      (d - ∑ α, μ α) + (k - 1) ≤ 1) ∧
    (∀ (g : Polynomial ℝ), InIntHPlus d g →
      IsHyperbolic (hookPolyPg d d g) (fun _ => 1) →
      ∀ (x : Fin d → ℝ), ∑ i, x i = 0 → x ≠ 0 →
      ∀ (ξ : ℝ), ξ ≠ 0 →
      (TgOp d d g (rootPoly x)).eval ξ = 0 →
      (TgOp d d g (rootPoly x)).derivative.eval ξ = 0 →
      ∃ (a b : ℕ) (lam : ℝ),
        2 ≤ a ∧ 2 ≤ b ∧ a + b = d ∧ 0 < lam ∧
        rootPoly x =
          (Polynomial.X + Polynomial.C (lam * (b : ℝ))) ^ a *
          (Polynomial.X - Polynomial.C (lam * (a : ℝ))) ^ b) := by
  have hpart1 :
      ∀ {k : ℕ} (_ : 1 ≤ k) (u : Fin k → ℝ) (_ : StrictMono u)
        (μ : Fin k → ℕ) (_ : ∀ α, 2 ≤ μ α) (_ : ∑ α, μ α ≤ d)
        (Pα : Fin k → Polynomial ℝ) (_ : ∀ α, (Pα α).natDegree ≤ μ α - 2),
        let M := ∑ α : Fin k, Pα α * (Polynomial.X - Polynomial.C (u α)) ^ (d - μ α)
        M ≠ 0 → M.natDegree = d - 2 → IsRealRooted M → M.roots.Nodup →
        (d - ∑ α, μ α) + (k - 1) ≤ 1 := by
    intro k hk u hu μ hμ hsum Pα hPα M hMne hMdeg hMR hMnd
    exact rp1_rolle_induction k hk d u hu.injective μ hμ hsum Pα hPα M rfl hMne hMdeg.le
      (by omega) hMR hMnd
  refine ⟨hpart1, ?_⟩
  intro g hg hhyp x hx_sum hx_ne ξ hξ hP0 hP1
  -- Factor rootPoly x into its r distinct roots u_1 < ... < u_r with multiplicities μ_α ≥ 1.
  have hx_real : IsRealRooted (rootPoly x) :=
    isRealRooted_prod Finset.univ _ (fun _ _ => isRealRooted_X_sub_C _)
  have hx_monic : (rootPoly x).Monic := rootPoly_monic x
  have hx_ne_poly : rootPoly x ≠ 0 := hx_monic.ne_zero
  set Rset : Finset ℝ := (rootPoly x).roots.toFinset
  set r : ℕ := Rset.card
  let isoR : Fin r ≃o Rset := Rset.orderIsoOfFin rfl
  let u : Fin r → ℝ := Rset.orderEmbOfFin rfl
  have hu : StrictMono u := (Rset.orderEmbOfFin rfl).strictMono
  have hu_eq : ∀ α : Fin r, u α = (isoR α).1 := fun _ => rfl
  let μ : Fin r → ℕ := fun α => (rootPoly x).roots.count (u α)
  have hμ_pos : ∀ α, 1 ≤ μ α := fun α => by
    have hmem : u α ∈ (rootPoly x).roots :=
      Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem Rset rfl α)
    exact Multiset.count_pos.mpr hmem
  have hfac : rootPoly x = ∏ α : Fin r, (X - C (u α)) ^ μ α := by
    have hsplit := isRealRooted_eq_C_mul_prod_roots hx_real
    rw [hx_monic.leadingCoeff, map_one, one_mul] at hsplit
    conv_lhs => rw [hsplit]
    rw [prod_multiset_map_eq_toFinset_pow]
    refine Finset.prod_bij (fun a ha => isoR.symm ⟨a, ha⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ h
      have h' := congrArg (fun α => (isoR α).1) h
      simpa using h'
    · intro α _
      refine ⟨u α, Finset.orderEmbOfFin_mem Rset rfl α, ?_⟩
      exact isoR.symm_apply_apply α
    · intro a ha
      have heq : u (isoR.symm ⟨a, ha⟩) = a := by
        rw [hu_eq, OrderIso.apply_symm_apply]
      simp only [μ, heq]
  have hsum_μ : ∑ α : Fin r, μ α = d := by
    have hdeg := congrArg Polynomial.natDegree hfac
    rw [rootPoly_natDegree, Polynomial.natDegree_prod_of_monic _ _
      (fun α _ => (Polynomial.monic_X_sub_C _).pow _)] at hdeg
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
    exact hdeg.symm
  have hsum_μu : ∑ α : Fin r, (μ α : ℝ) * u α = 0 := by
    have hroots_eq : (rootPoly x).roots = ∑ α : Fin r, Multiset.replicate (μ α) (u α) := by
      rw [hfac]
      have hprod_r : ∀ s : Finset (Fin r),
          (∏ α ∈ s, (X - C (u α)) ^ μ α).roots = ∑ α ∈ s, Multiset.replicate (μ α) (u α) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha,
            Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
              (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
            Polynomial.roots_pow, Polynomial.roots_X_sub_C, ih, Finset.sum_insert ha,
            Multiset.nsmul_singleton]
      exact hprod_r Finset.univ
    have hroots_sum : (rootPoly x).roots.sum = ∑ α : Fin r, (μ α : ℝ) * u α := by
      rw [hroots_eq, Multiset.sum_sum]
      refine Finset.sum_congr rfl fun α _ => by simp [nsmul_eq_mul]
    have hroots_x : (rootPoly x).roots = Finset.univ.val.map x := by
      unfold rootPoly
      have hprod_roots : ∀ s : Finset (Fin d),
          (∏ j ∈ s, (X - C (x j))).roots = s.val.map x := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha,
            Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
              (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)),
            Polynomial.roots_X_sub_C, ih, Finset.insert_val, Multiset.ndinsert_of_notMem ha,
            Multiset.map_cons]
          rfl
      exact hprod_roots Finset.univ
    have hx_roots_sum : (rootPoly x).roots.sum = ∑ i, x i := by
      rw [hroots_x]; rfl
    linarith [hroots_sum, hx_roots_sum, hx_sum]
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with hr0 | hr1
    · have : ∑ α : Fin r, μ α = 0 := by
        have : IsEmpty (Fin r) := by rw [hr0]; infer_instance
        simp [Finset.univ_eq_empty]
      omega
    · have hμ0 : μ ⟨0, by omega⟩ = d := by
        have h : ∑ α : Fin r, μ α = μ ⟨0, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · intro α _ hne; exfalso; apply hne; ext; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        omega
      have hu0 : u ⟨0, by omega⟩ = 0 := by
        have h : ∑ α : Fin r, (μ α : ℝ) * u α = (d : ℝ) * u ⟨0, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · rw [hμ0]
          · intro α _ hne; exfalso; apply hne; ext; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h] at hsum_μu
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_left_cancel₀ hd_ne (by linarith)
      apply hx_ne
      ext i
      have hroot : (rootPoly x).eval (x i) = 0 := by
        unfold rootPoly; rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hfac, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
      obtain ⟨α, _, hα⟩ := hroot
      have hα0 : α = ⟨0, by omega⟩ := by ext; omega
      rw [hα0, hu0] at hα
      have hμ0_ne : μ ⟨0, by omega⟩ ≠ 0 := by omega
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_zero, pow_eq_zero_iff hμ0_ne] at hα
      exact hα
  -- Apply Lemma 2.3 and Proposition 3.2.
  obtain ⟨hg_zs, hg_monic, hg_deg, r0, hr0_anti, hr0_pos, hg_eq⟩ := hg
  have hg' : InIntHPlus d g := ⟨hg_zs, hg_monic, hg_deg, r0, hr0_anti, hr0_pos, hg_eq⟩
  have hDg := proof_lem_2_3_Dg_interlace hd r0 hr0_anti hr0_pos
  rw [← hg_eq] at hDg
  obtain ⟨ν, hν_anti, hν_pos, hν_root, _⟩ := hDg.2.2.2.1
  obtain ⟨Pα, hPα_zero, hPα_deg, hM_eq⟩ :=
    proof_prop_3_2_apolarity hd g hg' hhyp x hx_sum hx_ne ξ hξ hP0 hP1 hr2 u hu μ hμ_pos hfac
      ν hν_anti hν_pos hν_root
  set M : Polynomial ℝ := ∏ l : Fin (d - 2), (C ξ + C (ν l) * X)
  have hM_fac : M = C (∏ l : Fin (d - 2), ν l) *
      ∏ l : Fin (d - 2), (X - C (-ξ / ν l)) := by
    simp only [M, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    have hνne : ν l ≠ 0 := (hν_pos l).ne'
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hνne, map_neg, sub_neg_eq_add, add_comm]
  have hprod_ν_ne : ∏ l : Fin (d - 2), ν l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => (hν_pos l).ne'
  have hM_ne : M ≠ 0 := by
    rw [hM_fac]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hprod_ν_ne)
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)
  have hM_deg : M.natDegree = d - 2 := by
    rw [hM_fac, Polynomial.natDegree_C_mul hprod_ν_ne,
      Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
  have hM_R : IsRealRooted M := by
    rw [hM_fac]
    exact isRealRooted_mul (isRealRooted_C _)
      (isRealRooted_prod Finset.univ _ (fun _ _ => isRealRooted_X_sub_C _))
  have hM_nd : M.roots.Nodup := by
    have hroots_M : M.roots = Finset.univ.val.map (fun l : Fin (d - 2) => -ξ / ν l) := by
      rw [hM_fac, Polynomial.roots_C_mul _ hprod_ν_ne]
      have hprod_roots : ∀ s : Finset (Fin (d - 2)),
          (∏ l ∈ s, (X - C (-ξ / ν l))).roots = s.val.map (fun l => -ξ / ν l) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha,
            Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
              (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)),
            Polynomial.roots_X_sub_C, ih, Finset.insert_val, Multiset.ndinsert_of_notMem ha,
            Multiset.map_cons]
          rfl
      exact hprod_roots Finset.univ
    rw [hroots_M]
    refine Multiset.Nodup.map ?_ Finset.univ.nodup
    intro l₁ l₂ h
    have h1 : ν l₁ = ν l₂ := by
      have hne1 : ν l₁ ≠ 0 := (hν_pos l₁).ne'
      have hne2 : ν l₂ ≠ 0 := (hν_pos l₂).ne'
      have h' := congrArg (fun z => z * (ν l₁ * ν l₂)) h
      field_simp [hne1, hne2] at h'
      linarith
    exact hν_anti.injective h1
  -- Restrict to S = {α : Fin r | 2 ≤ μ α}.
  let S : Finset (Fin r) := Finset.univ.filter (fun α => 2 ≤ μ α)
  set k : ℕ := S.card
  let isoS : Fin k ≃o S := S.orderIsoOfFin rfl
  let embS : Fin k ↪o Fin r := S.orderEmbOfFin rfl
  have hemb_eq : ∀ β : Fin k, embS β = (isoS β).1 := fun _ => rfl
  have hM_S : M = ∑ β : Fin k, Pα (embS β) * (X - C (u (embS β))) ^ (d - μ (embS β)) := by
    rw [hM_eq]
    have hfilt : ∑ α : Fin r, Pα α * (X - C (u α)) ^ (d - μ α) =
        ∑ α ∈ S, Pα α * (X - C (u α)) ^ (d - μ α) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α => 2 ≤ μ α)]
      have hzero : ∑ α ∈ Finset.univ.filter (fun α => ¬ 2 ≤ μ α),
          Pα α * (X - C (u α)) ^ (d - μ α) = 0 := by
        refine Finset.sum_eq_zero fun α hα => ?_
        have hle1 : μ α ≤ 1 := by have := (Finset.mem_filter.mp hα).2; omega
        rw [hPα_zero α hle1, zero_mul]
      rw [hzero, add_zero]
    rw [hfilt]
    refine (Finset.sum_bij (fun β _ => embS β)
      (fun β _ => Finset.orderEmbOfFin_mem S rfl β)
      (fun _ _ _ _ h => embS.injective h)
      (fun α hα => ⟨isoS.symm ⟨α, hα⟩, Finset.mem_univ _, by
        rw [hemb_eq, OrderIso.apply_symm_apply]⟩)
      (fun _ _ => rfl)).symm
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have hempty : IsEmpty (Fin k) := by rw [hk_eq]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hM_S
    exact hM_ne hM_S
  have hsum_S_le : ∑ β : Fin k, μ (embS β) ≤ d := by
    have h1 : ∑ β : Fin k, μ (embS β) = ∑ α ∈ S, μ α :=
      Finset.sum_bij (fun β _ => embS β)
        (fun β _ => Finset.orderEmbOfFin_mem S rfl β)
        (fun _ _ _ _ h => embS.injective h)
        (fun α hα => ⟨isoS.symm ⟨α, hα⟩, Finset.mem_univ _, by
          rw [hemb_eq, OrderIso.apply_symm_apply]⟩)
        (fun _ _ => rfl)
    rw [h1, ← hsum_μ]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hineq := hpart1 hk_pos (fun β => u (embS β)) (hu.comp embS.strictMono)
    (fun β => μ (embS β)) (fun β => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl β)).2)
    hsum_S_le (fun β => Pα (embS β))
    (fun β => hPα_deg (embS β) (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl β)).2)
    (hM_S ▸ hM_ne) (hM_S ▸ hM_deg) (hM_S ▸ hM_R) (hM_S ▸ hM_nd)
  -- Case analysis on k ∈ {1, 2} (k ≥ 3 contradicts hineq).
  have hk_le2 : k ≤ 2 := by omega
  rcases (by omega : k = 1 ∨ k = 2) with hk1 | hk2
  · -- k = 1: impossible because P becomes a rescaling of g, which has d simple roots!
    exfalso
    set β₀ : Fin k := ⟨0, by omega⟩
    set α₀ : Fin r := embS β₀
    have hS_sum : ∑ β : Fin k, μ (embS β) = μ α₀ := by
      rw [Finset.sum_eq_single β₀]
      · intro β _ hne; exfalso; apply hne; ext; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hS_sum] at hineq
    have hμ0_lt : μ α₀ < d := by
      have hex : ∃ α₁ : Fin r, α₁ ≠ α₀ := by
        by_cases h0 : α₀.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      obtain ⟨α₁, hα₁⟩ := hex
      have hpair : μ α₀ + μ α₁ ≤ ∑ α : Fin r, μ α := by
        have hsub : ({α₀, α₁} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := μ) hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hα₁.symm] at hle
        exact hle
      have := hμ_pos α₁; omega
    have hμ0_eq : μ α₀ = d - 1 := by omega
    -- There is exactly one other root α₁ with μ α₁ = 1!
    have hr_eq2 : r = 2 := by
      have hrem : ∑ α ∈ Finset.univ.erase α₀, μ α = 1 := by
        have h := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ α₀)
        omega
      have hcard_le : (Finset.univ.erase α₀).card ≤ 1 := by
        calc (Finset.univ.erase α₀).card = ∑ _α ∈ Finset.univ.erase α₀, 1 := by simp
          _ ≤ ∑ α ∈ Finset.univ.erase α₀, μ α := Finset.sum_le_sum fun α _ => hμ_pos α
          _ = 1 := hrem
      rw [Finset.card_erase_of_mem (Finset.mem_univ α₀), Finset.card_fin] at hcard_le
      omega
    obtain ⟨α₁, hα₁_ne⟩ : ∃ α₁ : Fin r, α₁ ≠ α₀ := by
      by_cases h0 : α₀.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    have huniv2 : (Finset.univ : Finset (Fin r)) = {α₀, α₁} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hα₁_ne.symm, Finset.card_fin]; omega)).symm
    have hμ1_eq : μ α₁ = 1 := by
      rw [huniv2, Finset.sum_pair hα₁_ne.symm, hμ0_eq] at hsum_μ; omega
    have hsum_pair : ((d - 1 : ℕ) : ℝ) * u α₀ + u α₁ = 0 := by
      rw [huniv2, Finset.sum_pair hα₁_ne.symm, hμ0_eq, hμ1_eq] at hsum_μu
      simpa using hsum_μu
    have hu0_ne : u α₀ ≠ 0 := by
      intro h0
      have hu1 : u α₁ = 0 := by rw [h0, mul_zero, zero_add] at hsum_pair; exact hsum_pair
      exact hα₁_ne (hu.injective (hu1.trans h0.symm))
    let c : ℝ := -u α₀
    have hc_ne : c ≠ 0 := neg_ne_zero.mpr hu0_ne
    have hu1_eq : u α₁ = ((d : ℝ) - 1) * c := by
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast] at hsum_pair
      simp only [c]; linarith
    have hrx_g0 : rootPoly x = C (c ^ d) * (g0Plus d).comp (C c⁻¹ * X) := by
      rw [hfac, huniv2, Finset.prod_pair hα₁_ne.symm, hμ0_eq, hμ1_eq, pow_one, hu1_eq,
        show u α₀ = -c by simp [c], map_neg, sub_neg_eq_add]
      unfold g0Plus
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
      have hpow_split : C (c ^ d) = C c * C (c ^ (d - 1)) := by
        rw [← map_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
      have h1 : C c * (C c⁻¹ * X - C ((d : ℝ) - 1)) = X - C (((d : ℝ) - 1) * c) := by
        rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul, ← map_mul,
          mul_comm c]
      have h2 : C (c ^ (d - 1)) * (C c⁻¹ * X + 1) ^ (d - 1) = (X + C c) ^ (d - 1) := by
        rw [map_pow, ← mul_pow, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne,
          map_one, one_mul]
      calc (X + C c) ^ (d - 1) * (X - C (((d : ℝ) - 1) * c))
          = (C c * (C c⁻¹ * X - C ((d : ℝ) - 1))) *
              (C (c ^ (d - 1)) * (C c⁻¹ * X + 1) ^ (d - 1)) := by rw [h1, h2, mul_comm]
        _ = C (c ^ d) * ((C c⁻¹ * X - C ((d : ℝ) - 1)) * (C c⁻¹ * X + 1) ^ (d - 1)) := by
            rw [hpow_split]; ring
    -- Compute P = TgOp d d g (rootPoly x) = C (c^d) * g.comp (C c⁻¹ * X)
    let x0 : Fin d → ℝ := fun i => if i.val = 0 then (d : ℝ) - 1 else -1
    have hrx0 : rootPoly x0 = g0Plus d := by
      unfold rootPoly g0Plus
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
      have h0_eq : (X - C (x0 ⟨0, by omega⟩) : Polynomial ℝ) = X - C ((d : ℝ) - 1) := by
        simp [x0]
      have hterm : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
          (X - C (x0 i) : Polynomial ℝ) = X + 1 := by
        intro i hi
        have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [x0, hi0]
      rw [h0_eq, Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hrx_scale : rootPoly x = rootPoly (fun i => c * x0 i) := by
      rw [hrx_g0, ← hrx0]
      unfold rootPoly
      rw [Polynomial.prod_comp]
      have hpow_prod : C (c ^ d) = ∏ _i : Fin d, C c := by
        rw [Finset.prod_const, Finset.card_fin, map_pow]
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
    have hP_eq : TgOp d d g (rootPoly x) = C (c ^ d) * g.comp (C c⁻¹ * X) := by
      rw [hrx_scale, TgOp_scale_rootPoly le_rfl g x0 hc_ne, hrx0, TgOp_g0Plus (by omega) hg_zs]
    -- But g has d strictly distinct real roots, so P has no multiple roots!
    have hg_nd : g.roots.Nodup := by
      rw [hg_eq, Polynomial.roots_mul, Polynomial.roots_X_add_C]
      · have hprod_roots : ∀ s : Finset (Fin (d - 1)),
            (∏ i ∈ s, (X - C (r0 i))).roots = s.val.map r0 := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha,
              Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
                (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)),
              Polynomial.roots_X_sub_C, ih, Finset.insert_val, Multiset.ndinsert_of_notMem ha,
              Multiset.map_cons]
            rfl
        rw [hprod_roots Finset.univ]
        have hnd_r0 : (Finset.univ.val.map r0).Nodup :=
          Multiset.Nodup.map hr0_anti.injective Finset.univ.nodup
        rw [show ({-(∑ i, r0 i)} : Multiset ℝ) + Finset.univ.val.map r0 =
          (-(∑ i, r0 i)) ::ₘ Finset.univ.val.map r0 from rfl, Multiset.nodup_cons]
        refine ⟨?_, hnd_r0⟩
        intro hmem
        obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
        have hsum_pos : 0 < ∑ j : Fin (d - 1), r0 j :=
          Finset.sum_pos (fun j _ => hr0_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have := hr0_pos i
        linarith
      · exact mul_ne_zero (Polynomial.X_add_C_ne_zero _)
          (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)
    have hg_root0 : g.eval (c⁻¹ * ξ) = 0 := by
      rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hP0
      exact mul_left_cancel₀ (pow_ne_zero d hc_ne) (by linarith)
    have hg_deriv0 : g.derivative.eval (c⁻¹ * ξ) = 0 := by
      rw [hP_eq, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X, mul_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hP1
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hc_ne) (inv_ne_zero hc_ne))
        (by linarith)
    have hdvd2 : (X - C (c⁻¹ * ξ)) ^ 2 ∣ g := by
      refine dvd_pow_of_deriv_eval_zero fun j hj => ?_
      rcases j with _ | _ | j'
      · simpa using hg_root0
      · simpa using hg_deriv0
      · omega
    have hg_ne : g ≠ 0 := hg_monic.ne_zero
    have hmult2 : 2 ≤ g.rootMultiplicity (c⁻¹ * ξ) := (Polynomial.le_rootMultiplicity_iff hg_ne).mpr hdvd2
    have hcnt1 : g.roots.count (c⁻¹ * ξ) ≤ 1 := Multiset.nodup_iff_count_le_one.mp hg_nd _
    rw [Polynomial.count_roots] at hcnt1; omega
  · -- k = 2: forced 2-block partition!
    have hS_full : ∑ β : Fin k, μ (embS β) = d := by omega
    have hS_eq_univ : S = Finset.univ := by
      by_contra hne
      have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
      obtain ⟨α', hα'⟩ := Finset.exists_of_ssubset hss
      have h1 : ∑ β : Fin k, μ (embS β) = ∑ α ∈ S, μ α :=
        Finset.sum_bij (fun β _ => embS β)
          (fun β _ => Finset.orderEmbOfFin_mem S rfl β)
          (fun _ _ _ _ h => embS.injective h)
          (fun α hα => ⟨isoS.symm ⟨α, hα⟩, Finset.mem_univ _, by
            rw [hemb_eq, OrderIso.apply_symm_apply]⟩)
          (fun _ _ => rfl)
      have h2 : ∑ α ∈ insert α' S, μ α ≤ ∑ α : Fin r, μ α :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      rw [Finset.sum_insert hα'.2] at h2
      have := hμ_pos α'; omega
    have hr_eq2 : r = 2 := by
      have : r = (Finset.univ : Finset (Fin r)).card := (Finset.card_fin r).symm
      rw [this, ← hS_eq_univ]; exact hk2
    let α0 : Fin r := ⟨0, by omega⟩
    let α1 : Fin r := ⟨1, by omega⟩
    have hα01 : α0 ≠ α1 := by intro h; have := congrArg Fin.val h; simp [α0, α1] at this
    have huniv2 : (Finset.univ : Finset (Fin r)) = {α0, α1} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hα01, Finset.card_fin]; omega)).symm
    have hα0S : α0 ∈ S := by rw [hS_eq_univ]; exact Finset.mem_univ α0
    have hα1S : α1 ∈ S := by rw [hS_eq_univ]; exact Finset.mem_univ α1
    have hμ0_ge : 2 ≤ μ α0 := (Finset.mem_filter.mp hα0S).2
    have hμ1_ge : 2 ≤ μ α1 := (Finset.mem_filter.mp hα1S).2
    have hab : μ α0 + μ α1 = d := by
      rw [huniv2, Finset.sum_pair hα01] at hsum_μ; exact hsum_μ
    have hsum_ab : (μ α0 : ℝ) * u α0 + (μ α1 : ℝ) * u α1 = 0 := by
      rw [huniv2, Finset.sum_pair hα01] at hsum_μu; exact hsum_μu
    have hu_lt : u α0 < u α1 := hu (by show α0.val < α1.val; simp [α0, α1])
    let a : ℕ := μ α0
    let b : ℕ := μ α1
    let lam : ℝ := u α1 / (a : ℝ)
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu1_pos : 0 < u α1 := by nlinarith
    have hlam_pos : 0 < lam := div_pos hu1_pos ha_pos
    have hu1_eq : u α1 = lam * (a : ℝ) := by simp only [lam]; field_simp [ha_pos.ne']
    have hu0_eq : u α0 = -(lam * (b : ℝ)) := by
      have hsum_ab' : (a : ℝ) * u α0 + (b : ℝ) * u α1 = 0 := hsum_ab
      rw [hu1_eq] at hsum_ab'
      have : (a : ℝ) * u α0 = -(b : ℝ) * (lam * (a : ℝ)) := by linarith
      exact mul_left_cancel₀ ha_pos.ne' (by linarith)
    refine ⟨a, b, lam, hμ0_ge, hμ1_ge, hab, hlam_pos, ?_⟩
    rw [hfac, huniv2, Finset.prod_pair hα01, hu0_eq, hu1_eq, map_neg, sub_neg_eq_add]

end BLS082

end
