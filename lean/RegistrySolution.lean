/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Basic
import BLS082

/-!
# Standalone Palomar Comparator Solution (`BLS082Registry`)

Complete unconditional proofs matching `RegistryChallenge.lean` verbatim from `BLS082`.
-/

@[expose] public section

namespace BLS082Registry

def IsRealRooted (p : Polynomial ℝ) : Prop :=
  p.Splits

noncomputable def polyLe (m : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  Polynomial.degreeLT ℝ (m + 1)

noncomputable def polyZeroSum (m : ℕ) : Submodule ℝ (Polynomial ℝ) :=
  Polynomial.degreeLT ℝ (m + 1) ⊓ LinearMap.ker (Polynomial.lcoeff ℝ (m - 1))

def IsZeroSumPreserver (n d : ℕ) (T : Polynomial ℝ → Polynomial ℝ) : Prop :=
  ∀ f ∈ polyZeroSum n, IsRealRooted f → T f ∈ polyZeroSum d ∧ IsRealRooted (T f)

noncomputable def diagOp (n d : ℕ) (γ : ℕ → ℝ) (f : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    if k = 1 then 0 else Polynomial.C (γ k * f.coeff (n - k)) * Polynomial.X ^ (d - k)

noncomputable def g0Minus (n : ℕ) : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C ((n : ℝ) - 1)) * (Polynomial.X - 1) ^ (n - 1)

noncomputable def normCoeff (d : ℕ) (g : Polynomial ℝ) (k : ℕ) : ℝ :=
  g.coeff (d - k) / (Nat.choose d k : ℝ)

noncomputable def TgOp (n d : ℕ) (g h : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    if k = 1 then 0
    else Polynomial.C ((Nat.choose d k : ℝ) * normCoeff d g k * normCoeff n h k /
      (1 - (k : ℝ))) * Polynomial.X ^ (d - k)

noncomputable def polarDeriv (m : ℕ) (f : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (m : ℝ) * f - Polynomial.X * f.derivative

noncomputable def szegoComp (m : ℕ) (f h : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.C ((Nat.choose m k : ℝ) * normCoeff m f k * normCoeff m h k) *
      Polynomial.X ^ (m - k)

noncomputable def eTilde (n k : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C ((Nat.choose n k : ℝ)⁻¹) * MvPolynomial.esymm (Fin n) ℝ k

noncomputable def hookPoly (n d : ℕ) (a : ℕ → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i ∈ Finset.Icc 1 (min n d),
    MvPolynomial.C (a i) * (eTilde n 1) ^ (d - i) * eTilde n i

def IsHookShaped (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ a : ℕ → ℝ, p = hookPoly n d a

noncomputable def hookPolyPgCoeff (d : ℕ) (g : Polynomial ℝ) (i : ℕ) : ℝ :=
  if i = 1 then
    normCoeff d g 0 -
      ∑ l ∈ Finset.Icc 2 d,
        ∑ j ∈ Finset.Icc l d,
          (-1 : ℝ) ^ (j - l) * (Nat.choose j l : ℝ) *
            ((Nat.choose d j : ℝ) * normCoeff d g j / (1 - (j : ℝ)))
  else if 2 ≤ i ∧ i ≤ d then
    ∑ j ∈ Finset.Icc i d,
      (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ) *
        ((Nat.choose d j : ℝ) * normCoeff d g j / (1 - (j : ℝ)))
  else 0

noncomputable def hookPolyPg (n d : ℕ) (g : Polynomial ℝ) : MvPolynomial (Fin n) ℝ :=
  hookPoly n d (hookPolyPgCoeff d g)

noncomputable def slicePoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    Polynomial ℝ :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) p

def IsHyperbolic {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  MvPolynomial.eval v p ≠ 0 ∧ ∀ x : Fin n → ℝ, IsRealRooted (slicePoly p x v)

noncomputable def dirDerivOne {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.pderiv i p

noncomputable def mixedDerivOne {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  (dirDerivOne p) ^ 2 - p * dirDerivOne (dirDerivOne p)

noncomputable def rootPoly {d : ℕ} (x : Fin d → ℝ) : Polynomial ℝ :=
  ∏ j : Fin d, (Polynomial.X - Polynomial.C (x j))

def HasOneSideAtLeastSubOne (d : ℕ) (g : Polynomial ℝ) : Prop :=
  g.natDegree = d ∧ IsRealRooted g ∧
    (d - 1 ≤ (g.roots.filter (fun r => 0 ≤ r)).card ∨
     d - 1 ≤ (g.roots.filter (fun r => r ≤ 0)).card)

def HasAllFiniteRootsOneSide (g : Polynomial ℝ) : Prop :=
  IsRealRooted g ∧ ((∀ r ∈ g.roots, 0 ≤ r) ∨ (∀ r ∈ g.roots, r ≤ 0))

def InHPlus (d : ℕ) (g : Polynomial ℝ) : Prop :=
  g ∈ polyZeroSum d ∧ g.Monic ∧ g.natDegree = d ∧
    ∃ r : Fin (d - 1) → ℝ, (∀ i, 0 ≤ r i) ∧
      g = (Polynomial.X + Polynomial.C (∑ i, r i)) *
        ∏ i, (Polynomial.X - Polynomial.C (r i))

def InIntHPlus (d : ℕ) (g : Polynomial ℝ) : Prop :=
  g ∈ polyZeroSum d ∧ g.Monic ∧ g.natDegree = d ∧
    ∃ r : Fin (d - 1) → ℝ, StrictAnti r ∧ (∀ i, 0 < r i) ∧
      g = (Polynomial.X + Polynomial.C (∑ i, r i)) *
        ∏ i, (Polynomial.X - Polynomial.C (r i))

noncomputable def bezoutianMatrix (m : ℕ) (A B : Polynomial ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (fun i j =>
    ∑ k ∈ Finset.range (min i.val j.val + 1),
      (A.coeff (i.val + j.val + 1 - k) * B.coeff k -
       A.coeff k * B.coeff (i.val + j.val + 1 - k)))

noncomputable def gNonExt (d : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ (d - 5) * (Polynomial.X + 6) * (Polynomial.X - 1) ^ 2 * (Polynomial.X - 2) ^ 2

noncomputable def pConj22 (n d : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (2 : ℝ) * (eTilde n 1) ^ d - (eTilde n 1) ^ (d - 2) * eTilde n 2

def IsRationalSOS {n : ℕ} (F : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℚ) (q : Fin k → MvPolynomial (Fin n) ℚ),
    (∀ j, 0 ≤ c j) ∧
    F = ∑ j : Fin k, MvPolynomial.C (c j : ℝ) * (MvPolynomial.map (Rat.castHom ℝ) (q j)) ^ 2

noncomputable def prop32Subspace (d : ℕ) {r : ℕ} (u : Fin r → ℝ) (μ : Fin r → ℕ) :
    Submodule ℝ (Polynomial ℝ) :=
  Submodule.span ℝ { p : Polynomial ℝ |
    ∃ (α : Fin r) (k : ℕ), 2 ≤ μ α ∧ k ≤ μ α - 2 ∧
      p = Polynomial.X ^ k * (Polynomial.X - Polynomial.C (u α)) ^ (d - μ α) }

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
  BLS082.thm_1_1_main hd hnd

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
  BLS082.thm_1_3_smoothness_bezout hd g hg

theorem thm_1_4_nonext
    {d : ℕ} (hd : 5 ≤ d) :
    InHPlus d (gNonExt d) ∧
    IsZeroSumPreserver d d (TgOp d d (gNonExt d)) ∧
    ¬ ∃ T' : polyLe d →ₗ[ℝ] polyLe d,
      (∀ f : polyLe d, IsRealRooted f.1 → IsRealRooted (T' f).1) ∧
      (∀ f : polyLe d, f.1 ∈ polyZeroSum d → (T' f).1 = TgOp d d (gNonExt d) f.1) :=
  BLS082.thm_1_4_nonext hd

theorem thm_1_5_conj22_disproof
    {n d : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    IsHookShaped n d (pConj22 n d) ∧
    MvPolynomial.eval (fun _ => 1) (pConj22 n d) = 1 ∧
    ¬ IsHyperbolic (pConj22 n d) (fun _ => 1) ∧
    IsRationalSOS (mixedDerivOne (pConj22 n d)) :=
  BLS082.thm_1_5_conj22_disproof hd hn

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
  BLS082.prop_3_2_subspace_dim hd hr u hu μ hμ_pos hμ_sum

end BLS082Registry

end
