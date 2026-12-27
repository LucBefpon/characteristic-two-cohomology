import PhaseTwo.ManuscriptEarlyKoszulBound
import PhaseTwo.RepCFaceDegree

/-! # Free surviving weight monoids -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] 
  [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ} {J : Finset F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.ExtensionA204.OrbitAndOrdinary PhaseTwo.Orbit PhaseTwo.ManuscriptLate.Generators
open CharTwo.Extension.OrbitGeometry CharTwo.Extension2C.PoincareOrbits
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines

/-- Freeness is an additive monoid isomorphism, initially with no finiteness premise. -/
def FreeFace (d : F.Data) (J : Finset F.P) : Prop :=
  ∃ I : Type, Nonempty (face d J ≃+ (I →₀ ℕ))

theorem unit_indecomposable (e : face d J ≃+ (I →₀ ℕ)) (i : I) :
    Indecomposable (face d J) (e.symm (Finsupp.single i 1)).val := by
  let u := e.symm (Finsupp.single i 1)
  refine ⟨u.property,?_,?_⟩
  · intro h
    have he := congrArg e (show u = 0 from Subtype.ext h)
    rw [show e u = _ from e.apply_symm_apply _,map_zero] at he
    simpa using DFunLike.congr_fun he i
  intro a ha b hb hab
  let x : face d J := ⟨a,ha⟩
  let y : face d J := ⟨b,hb⟩
  have he := congrArg e (show x+y = u from Subtype.ext hab)
  rw [map_add,show e u = _ from e.apply_symm_apply _] at he
  have hz (j : I) (hj : j ≠ i) : e x j = 0 ∧ e y j = 0 := by
    have h := DFunLike.congr_fun he j
    rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hj] at h
    omega
  have h := DFunLike.congr_fun he i
  rw [Finsupp.add_apply,Finsupp.single_eq_same] at h
  rcases (show e x i = 0 ∨ e y i = 0 by omega) with h | h
  · left
    suffices x = 0 from congrArg Subtype.val this
    apply e.injective
    rw [map_zero]
    ext j
    exact if hj : j = i then hj.symm ▸ h else (hz j hj).1
  · right
    suffices y = 0 from congrArg Subtype.val this
    apply e.injective
    rw [map_zero]
    ext j
    exact if hj : j = i then hj.symm ▸ h else (hz j hj).2

theorem finite_basis (exp : d.Expansion) (hj : OppositionStable d J)
    (e : face d J ≃+ (I →₀ ℕ)) : Finite I := by
  let X := {m : F.P | Indecomposable (face d J) m}
  let : Finite X := (face_indecomposables_generate_and_finite exp hj).2
  let f : I → X := fun i => ⟨_,unit_indecomposable e i⟩
  apply Finite.of_injective f
  intro i j h
  have h' := e.symm.injective (show e.symm (Finsupp.single i 1) = e.symm (Finsupp.single j 1)
    from Subtype.ext (congrArg (fun z : X => z.val) h))
  by_contra hn
  have hh := DFunLike.congr_fun h' i
  rw [Finsupp.single_eq_same,Finsupp.single_eq_of_ne hn] at hh
  exact one_ne_zero hh

structure Coordinates (d : F.Data) (J : Finset F.P) (I : Type) where
  code : face d J →+ D I
  inj : Function.Injective code
  pos (i) : 0 ≤ code i
  surj (a : D I) : 0 ≤ a → ∃ i, code i = a

def coordinates [Fintype I] (e : face d J ≃+ (I →₀ ℕ)) : Coordinates d J I where
  code :=
    { toFun := fun i j => (e i j : ℤ)
      map_zero' := by ext j; simp
      map_add' := by intro i k;ext j;simp }
  inj := by
    intro x y h
    apply e.injective
    ext j
    exact Int.ofNat_injective (congrFun h j)
  pos := fun i j => Int.natCast_nonneg _
  surj a ha := by
    refine ⟨e.symm (Finsupp.equivFunOnFinite.symm fun i => (a i).toNat),?_⟩
    ext j
    change (e (e.symm _) j : ℤ) = a j
    rw [e.apply_symm_apply]
    exact Int.toNat_of_nonneg (ha j)

end
end PhaseTwo.Manuscript.Koszul
