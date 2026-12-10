import Mathlib

structure B6LatticeTriangle where
  a : ℤ × ℤ
  b : ℤ × ℤ
  c : ℤ × ℤ
  nondegenerate :
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0

def B6LatticeTriangle.embed (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

def B6LatticeTriangle.region (T : B6LatticeTriangle) : Set (ℝ × ℝ) :=
  convexHull ℝ {B6LatticeTriangle.embed T.a, B6LatticeTriangle.embed T.b,
    B6LatticeTriangle.embed T.c}

noncomputable def B6LatticeTriangle.boundaryCount (T : B6LatticeTriangle) : ℕ :=
  (B6LatticeTriangle.embed ⁻¹' frontier T.region).ncard

noncomputable def B6LatticeTriangle.interiorCount (T : B6LatticeTriangle) : ℕ :=
  (B6LatticeTriangle.embed ⁻¹' _root_.interior T.region).ncard

/-- Existence and forced collinearity at a given positive interior count. -/
def IsB6Collinear (k : ℕ) : Prop :=
  ∃ T : B6LatticeTriangle, T.boundaryCount = 6 ∧ T.interiorCount = k ∧
    ∀ U : B6LatticeTriangle, U.boundaryCount = 6 → U.interiorCount = k →
      Collinear ℝ (B6LatticeTriangle.embed ''
        (B6LatticeTriangle.embed ⁻¹' _root_.interior U.region))

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 0 < k → (IsB6Collinear k ↔ k = 1 ∨ k = 2)
