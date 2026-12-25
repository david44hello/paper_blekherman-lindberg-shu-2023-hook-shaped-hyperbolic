/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BLS082.Defs.Hyperbolic
public import BLS082.Proofs.ApolarityAndRP1Rolle
public import BLS082.Proofs.ElementaryAndSzego
public import BLS082.Proofs.MainAndSmoothness
public import BLS082.Proofs.Prop32SubspaceDim
public import BLS082.Proofs.TwoBlockAndCounterexamples

/-!
# Paper Statements (`BLS082`)

All twelve numbered theorems, propositions, and lemmas of
*The Blekherman–Lindberg–Shu (2023) conjecture on hook-shaped symmetric hyperbolic polynomials is true*,
proved unconditionally from Lean's three standard axioms alone with zero external bridges.
-/

public section

namespace BLS082

/-- Theorem 1.1: Resolution of Blekherman–Lindberg–Shu Conjecture 2.1 (both diagonal `0`-sum
preservers and hook-shaped symmetric hyperbolic polynomials for `γ_0 ≠ 0`) and exact
degree-losing classification (`γ_0 = 0`) for all `n ≥ d ≥ 1`. -/
theorem thm_1_1_main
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
        HasAllFiniteRootsOneSide (diagOp n d γ (g0Minus n)))) :=
  proof_thm_1_1_main hd hnd

/-- Theorem 1.2: 2-Block Krawtchouk–Descartes–Euler–Rolle Theorem for every `2`-block partition
`h_{a,b}(t) = (t + b)^a (t - a)^b` (`a, b ≥ 1`, `a + b = d`) and `g ∈ int(H_{+,0,d})`. -/
theorem thm_1_2_twoblock
    {d a b : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = d)
    (r : Fin (d - 1) → ℝ) (hr_anti : StrictAnti r) (hr_pos : ∀ i, 0 < r i) :
    let g := (Polynomial.X + Polynomial.C (∑ i, r i)) * ∏ i, (Polynomial.X - Polynomial.C (r i))
    let P := TgOp d d g ((Polynomial.X + Polynomial.C (b : ℝ)) ^ a *
      (Polynomial.X - Polynomial.C (a : ℝ)) ^ b)
    P.natDegree = d ∧
    IsRealRooted P ∧
    P.roots.Nodup ∧
    P.eval 0 ≠ 0 ∧
    (P.roots.filter (fun x => 0 < x)).card = a ∧
    (P.roots.filter (fun x => x < 0)).card = b ∧
    (2 ≤ b → ∀ x ∈ P.roots, 0 < x →
      (∃ i, (b : ℝ) * r i < x) ∧ (∃ i, x < (b : ℝ) * r i)) ∧
    (b = 1 → ∀ x, (x ∈ P.roots ∧ 0 < x) ↔ ∃ i, x = r i) ∧
    (2 ≤ a → ∀ x ∈ P.roots, x < 0 →
      (∃ i, -(a : ℝ) * r i < x) ∧ (∃ i, x < -(a : ℝ) * r i)) ∧
    (a = 1 → ∀ x, (x ∈ P.roots ∧ x < 0) ↔ ∃ i, x = -r i) :=
  proof_thm_1_2_twoblock hd ha hb hab r hr_anti hr_pos

/-- Theorem 1.3: For `d ≥ 2` and `g ∈ int(H_{+,0,d})`, real projective smoothness of
`{p_g(y) = 0} ⊂ ℝℙ^{d-1}` away from `{e_1(y) = 0}`, simplicity of every nonzero root and exact
`0`-multiplicity for all `x ∈ H_0 \ {0}`, strict interlacing of `Q = D(P)` and `P'` when `x`
has pairwise distinct coordinates, and exact slice-wise positive semidefinite Bézoutian
decomposition of `Δ_{1,1} p_g`. -/
theorem thm_1_3_smoothness_bezout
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
        0 ≤ MvPolynomial.eval (fun i => x i - t) (mixedDerivOne (hookPolyPg d d g)))) :=
  proof_thm_1_3_smoothness_bezout hd g hg

/-- Theorem 1.4: Non-diagonal non-extendability for every degree `d ≥ 5`: `T_{g_d}` is a `0`-sum
hyperbolicity preserver admitting no linear hyperbolicity-preserving extension on `ℝ[t]_d`. -/
theorem thm_1_4_nonext
    {d : ℕ} (hd : 5 ≤ d) :
    InHPlus d (gNonExt d) ∧
    IsZeroSumPreserver d d (TgOp d d (gNonExt d)) ∧
    ¬ ∃ T' : polyLe d →ₗ[ℝ] polyLe d,
      (∀ f : polyLe d, IsRealRooted f.1 → IsRealRooted (T' f).1) ∧
      (∀ f : polyLe d, f.1 ∈ polyZeroSum d → (T' f).1 = TgOp d d (gNonExt d) f.1) :=
  proof_thm_1_4_nonext hd

/-- Theorem 1.5: Disproof of the backward implication of Conjecture 2.2 for all `d ≥ 3, n ≥ 2`:
`p_{n,d}(x) = 2 (ẽ_1^n)^d - (ẽ_1^n)^{d-2} ẽ_2^n` is not hyperbolic with respect to `1`, yet
`Δ_{1,1} p_{n,d}` is an explicit rational sum of squares. -/
theorem thm_1_5_conj22_disproof
    {n d : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    IsHookShaped n d (pConj22 n d) ∧
    MvPolynomial.eval (fun _ => 1) (pConj22 n d) = 1 ∧
    ¬ IsHyperbolic (pConj22 n d) (fun _ => 1) ∧
    IsRationalSOS (mixedDerivOne (pConj22 n d)) :=
  proof_thm_1_5_conj22_disproof hd hn

/-- Lemma 2.1: Rolle collapse `n → d`. -/
theorem lem_2_1_rolle
    {n d : ℕ} (hd : 1 ≤ d) (hnd : d ≤ n)
    (g : Polynomial ℝ) (hg : g ∈ polyZeroSum d) (hg0 : g.coeff d = 1)
    (h : Polynomial ℝ) (hh : h ∈ polyZeroSum n) (hhR : IsRealRooted h) :
    let htilde :=
      Polynomial.C ((Nat.factorial d : ℝ) / (Nat.factorial n : ℝ)) *
        (Polynomial.derivative^[n - d] h)
    htilde ∈ polyZeroSum d ∧ IsRealRooted htilde ∧ TgOp n d g h = TgOp d d g htilde :=
  proof_lem_2_1_rolle hd hnd g hg hg0 h hh hhR

/-- Lemma 2.2: Degree-`(d - 2)` subspace identity, symmetry of `T_g`, and polar-derivative identity. -/
theorem lem_2_2_subspace
    {d : ℕ} (hd : 2 ≤ d)
    (g h q : Polynomial ℝ)
    (hg : g ∈ polyZeroSum d) (hh : h ∈ polyZeroSum d) (hq : q ∈ polyLe (d - 2)) :
    TgOp d d g q =
      Polynomial.C (-(1 / ((d : ℝ) * ((d : ℝ) - 1)))) * szegoComp (d - 2) (polarDeriv d g) q ∧
    TgOp d d g h = TgOp d d h g ∧
    polarDeriv d (TgOp d d g h) =
      Polynomial.C (-(1 / ((d : ℝ) * ((d : ℝ) - 1)))) *
        szegoComp (d - 2) (polarDeriv d g) (polarDeriv d h) :=
  proof_lem_2_2_subspace hd g h q hg hh hq

/-- Lemma 2.3: Strict interlacing of `D(g)` and strict sign alternation of `ã_k`. -/
theorem lem_2_3_Dg_interlace
    {d : ℕ} (hd : 3 ≤ d)
    (r : Fin (d - 1) → ℝ) (hr_anti : StrictAnti r) (hr_pos : ∀ i, 0 < r i) :
    let g := (Polynomial.X + Polynomial.C (∑ i, r i)) * ∏ i, (Polynomial.X - Polynomial.C (r i))
    (polarDeriv d g).natDegree = d - 2 ∧
    (polarDeriv d g).coeff (d - 2) = (d : ℝ) * ((d : ℝ) - 1) * normCoeff d g 2 ∧
    (polarDeriv d g).coeff (d - 2) < 0 ∧
    (∃ ν : Fin (d - 2) → ℝ,
      StrictAnti ν ∧
      (∀ j, 0 < ν j) ∧
      (∀ j, (polarDeriv d g).eval (ν j) = 0) ∧
      (∀ (j : Fin (d - 2)) (i1 i2 : Fin (d - 1)),
        i1.val = j.val → i2.val = j.val + 1 → r i2 < ν j ∧ ν j < r i1)) ∧
    (∀ k, 2 ≤ k → k ≤ d → 0 < (-1 : ℝ) ^ (k - 1) * normCoeff d g k) :=
  proof_lem_2_3_Dg_interlace hd r hr_anti hr_pos

/-- Lemma 2.4: Strict simplicity of nonzero roots in Schur–Szegő compositions. -/
theorem lem_2_4_szego_simple
    {M : ℕ} (hM : 1 ≤ M)
    (A B : Polynomial ℝ)
    (hAdeg : A.natDegree = M) (hAR : IsRealRooted A) (hAnd : A.roots.Nodup)
    (hApos : ∀ r ∈ A.roots, 0 < r)
    (hBdeg : B.natDegree = M) (hBR : IsRealRooted B)
    (hBmono : ¬ ∃ c : ℝ, B = Polynomial.C c * Polynomial.X ^ M) :
    ∀ w : ℝ, w ≠ 0 → (szegoComp M A B).eval w = 0 →
      (szegoComp M A B).derivative.eval w ≠ 0 :=
  proof_lem_2_4_szego_simple hM A B hAdeg hAR hAnd hApos hBdeg hBR hBmono

/-- Lemma 3.1: Hyperbolic singularity (`∇p(y*) = 0` at a multiple root along `1`). -/
theorem lem_3_1_hyp_sing
    {d : ℕ} (hd : 1 ≤ d)
    (p : MvPolynomial (Fin d) ℝ)
    (hp_hom : p ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ d)
    (hp_hyp : IsHyperbolic p (fun _ => 1))
    (y : Fin d → ℝ)
    (h0 : (slicePoly p y (fun _ => 1)).eval 0 = 0)
    (h1 : (slicePoly p y (fun _ => 1)).derivative.eval 0 = 0) :
    ∀ i : Fin d, MvPolynomial.eval y (MvPolynomial.pderiv i p) = 0 :=
  proof_lem_3_1_hyp_sing hd p hp_hom hp_hyp y h0 h1

/-- Proposition 3.2: Universal apolarity obstruction at nonzero singular points. -/
theorem prop_3_2_apolarity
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
        ∑ α : Fin r, Pα α * (Polynomial.X - Polynomial.C (u α)) ^ (d - μ α) :=
  proof_prop_3_2_apolarity hd g hg hhyp x hx_sum hx_ne ξ hξ hP0 hP1 hr u hu μ hμ_pos hfac
    ν hν_anti hν_pos hν_root

/-- Proposition 3.2 (dimension of the apolarity polynomial subspace `widehat{V_K^⊥}` in equation (4)):
for `d ≥ 3`, `r ≥ 2` strictly ordered real roots `u_1 < ⋯ < u_r` with multiplicities
`μ_α ≥ 1` summing to `d`, `prop32Subspace d u μ` consists precisely of all sums
`∑ α, Pα α * (X - C (u α))^(d - μ α)` with `Pα α = 0` when `μ α ≤ 1` and
`deg(Pα α) ≤ μ α - 2` when `μ α ≥ 2`, and has `ℝ`-dimension `d - r`. -/
theorem prop_3_2_subspace_dim
    {d : ℕ} (hd : 3 ≤ d)
    {r : ℕ} (hr : 2 ≤ r)
    (u : Fin r → ℝ) (hu : StrictMono u)
    (μ : Fin r → ℕ) (hμ_pos : ∀ α, 1 ≤ μ α) (hμ_sum : ∑ α, μ α = d) :
    (∀ p : Polynomial ℝ, p ∈ prop32Subspace d u μ ↔
      ∃ Pα : Fin r → Polynomial ℝ,
        (∀ α, μ α ≤ 1 → Pα α = 0) ∧
        (∀ α, 2 ≤ μ α → (Pα α).natDegree ≤ μ α - 2) ∧
        p = ∑ α : Fin r, Pα α * (Polynomial.X - Polynomial.C (u α)) ^ (d - μ α)) ∧
    Module.finrank ℝ (prop32Subspace d u μ) = d - r :=
  proof_prop_3_2_subspace_dim hd hr u hu μ hμ_pos hμ_sum

/-- Proposition 3.3: All-`d` `ℝℙ^1` Möbius–Rolle obstruction and forced `2`-block reduction. -/
theorem prop_3_3_rp1_rolle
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
          (Polynomial.X - Polynomial.C (lam * (a : ℝ))) ^ b) :=
  proof_prop_3_3_rp1_rolle hd

end BLS082

end
