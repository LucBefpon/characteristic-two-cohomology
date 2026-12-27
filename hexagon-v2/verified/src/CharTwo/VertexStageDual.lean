import CharTwo.VertexStageDetection

/-!
# The rational inverse system dual to the Ext stages

The coactions are obtained from ordinary Ext and dualization of
finite-dimensional representations.
-/
namespace CharTwo.Canonical.Stage.Tower
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R A : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [IsNoetherianRing R] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {U : IndexedAlgebra K R ℤ} [Module.Finite K (U.space 0)] {X : G.AlgebraAction R}
    {h : Graded U X} (Y : Tower h) (L : Internal U) (hd : G.separating)
    {m k : ℕ}

def ordinaryDual (m n : ℕ) : G.Representation (Module.Dual K (All U m n)) :=
  let := ordinary_finite L m n
  contra hd (Y.ordinary m n)

def degreeDual (m n : ℕ) (j : ℤ) : G.Representation (Module.Dual K (Degree U m n j)) :=
  let := degree_finite L m n j
  contra hd (Y.degree m n j)

def pieceDual (m n : ℕ) (j : ℤ) : G.Representation (Module.Dual K (Piece U m n j)) :=
  let := piece_finite L m n j
  contra hd (Y.piece m n j)

theorem ordinary_dual_transition (e : m ≤ k) (n : ℕ) :
    (Y.ordinaryDual L hd k n).TestMap (Y.ordinaryDual L hd m n)
      (allTransition U e n).dualMap := by
  let := ordinary_finite L m n
  let := ordinary_finite L k n
  exact contra_map hd _ _ _ (Y.ordinary_transition hd e n)

theorem degree_dual_transition (e : m ≤ k) (n : ℕ) (j : ℤ) :
    (Y.degreeDual L hd k n j).TestMap (Y.degreeDual L hd m n j)
      (degreeMap U e n j).dualMap := by
  let := degree_finite L m n j
  let := degree_finite L k n j
  exact contra_map hd _ _ _ (Y.degree_transition hd e n j)

theorem piece_dual_transition (e : m ≤ k) (n : ℕ) (j : ℤ) :
    (Y.pieceDual L hd k n j).TestMap (Y.pieceDual L hd m n j)
      (transition U e n j).dualMap := by
  let := piece_finite L m n j
  let := piece_finite L k n j
  exact contra_map hd _ _ _ (Y.piece_transition hd e n j)

theorem piece_dual_point (m n : ℕ) (j : ℤ) (g : G.Point K)
    (f : Module.Dual K (Piece U m n j)) (x : Piece U m n j) :
    (Y.pieceDual L hd m n j).onPoints g f x = f (act h m n j g⁻¹ x) := by
  let := piece_finite L m n j
  exact (contra_point hd (Y.piece m n j) g f x).trans
    (congrArg f (Y.piece_point m n j g⁻¹ x))

theorem coordinate_point (m n : ℕ) (p : ℤ) (g : G.Point K) (w : LimitDual U n p) :
    (Y.pieceDual L hd m n (-p)).onPoints g (coordinate U m n p w) =
      coordinate U m n p (limitAction h n p g w) :=
  LinearMap.ext fun x => Y.piece_dual_point L hd m n (-p) g _ x

end
end CharTwo.Canonical.Stage.Tower
