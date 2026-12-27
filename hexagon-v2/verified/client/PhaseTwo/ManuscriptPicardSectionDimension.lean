import PhaseTwo.ManuscriptPicardSectionOpen
import PhaseTwo.ABDimensionTensor

/-! # The dimension bound for the image of a Steinberg-section orbit -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open PhaseTwo.ManuscriptSpringer
open Algebra.TensorProduct

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem product_injective (g : Geometry d) (q : Lines D) (z : Fin F.rank → K)
    (w : G.Point R) (h : ∀ y : G.Point K, ∃ e : R →ₐ[K] K,
      Point.extend e w = y * D.cells z * y⁻¹) :
    ∃ m : A →ₐ[K] R ⊗[K] MvPolynomial (Fin F.rank) K, Function.Injective m := by
  let B := MvPolynomial (Fin F.rank) K
  let V := R ⊗[K] B
  let P := Product.tensor K R B
  let X : G.Point V := Point.extend P.left w * base V (D.cells z)⁻¹ *
    Point.extend P.right (patch q z)
  refine ⟨X.eval,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro a ha
  refine detects g q z a ?_
  intro k c
  obtain ⟨e,he⟩ := h k
  let b : B →ₐ[K] K := MvPolynomial.aeval c
  have hu : Point.extend (P.join e b) X =
      k * D.cells z * k⁻¹ * (D.cells z)⁻¹ * ManuscriptSpringer.atPoint (patch q z) c := by
    unfold X
    rw [map_mul,map_mul,Point.extend_extend,Point.extend_extend,P.first,P.second,extend_base,he]
    rfl
  rw [←hu,Point.extend_eval,ha,map_zero]

theorem dimension (g : Geometry d) (q : Lines D) (z : Fin F.rank → K)
    [Algebra.FiniteType K R] [IsDomain R] (w : G.Point R)
    (h : ∀ y : G.Point K, ∃ e : R →ₐ[K] K, Point.extend e w = y * D.cells z * y⁻¹) :
    (Module.finrank K G.lie : WithBot ℕ∞) ≤ (F.rank : WithBot ℕ∞) + ringKrullDim R := by
  let E := MvPolynomial.algebraTensorAlgEquiv K R (σ := Fin F.rank)
  obtain ⟨m,hm⟩ := product_injective g q z w h
  let := Function.Injective.isDomain E E.injective
  let := Algebra.FiniteType.trans (R := K) (S := R)
    (A := R ⊗[K] MvPolynomial (Fin F.rank) K) inferInstance inferInstance
  have hd := (group_lower (G := G) g.smooth).trans (Branch.dim_mono (f := m) hm)
  let := isJacobsonRing_of_finiteType (A := K) (B := R)
  let := Algebra.FiniteType.isNoetherianRing K R
  obtain ⟨n,hn⟩ := Local.affine_dim K R
  rw [E.toRingEquiv.ringKrullDim,Local.mvpoly_dim_fin hn,Nat.cast_add,add_comm,←hn] at hd
  exact hd

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
