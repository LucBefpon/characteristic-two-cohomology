import RealizationWordComparison
import RealizationCoefficients
import CharTwo.VertexDensePoints

/-! # The two coordinate algebras have precisely the same functions on words

A matrix coefficient and its antipode are identified using the
simple module with matching highest weight. These functions generate
the coordinate algebra. Density makes both identifications injective.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E) (P : Pins E)
variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data} (e' : Match d E') (P' : Pins E')
variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
  [Algebra.FiniteType L C] [IsDomain C] (g : Geometry E) (g' : Geometry E')
open CharTwo.Vertex.Family

include g in
theorem word_injective : Function.Injective (pull (word e P)) :=
  fun _ _ h => word_test e P g (congrFun h)

include g g'

theorem word_inclusion : (pull (word e P)).range ≤ (pull (word e' P')).range := by
  have ha : Algebra.adjoin L (entries H) ≤
      (pull (word e' P')).range.comap (pull (word e P)) := by
    apply Algebra.adjoin_le
    rintro b ⟨M,m,r,n,V,hs,f,x,hb⟩
    obtain ⟨b,⟨hd,v,hv⟩,_⟩ := g.classification hs
    obtain ⟨a,rfl⟩ := e.wt.surjective b
    obtain ⟨N,n₁,n₂,n₃,W,w,hw,ht⟩ := g'.irreducible
      ((e'.dominant_iff a).mpr ((e.dominant_iff a).mp hd))
    obtain ⟨u,_,hu⟩ := compare_words e P e' P' g g' V W hv hs hw ht
    let c := W.coeff (f.comp u.symm.toLinearMap) (u x)
    have hc (z : List (Letter d L)) :
        (word e' P' z).eval c = (word e P z).eval (V.coeff f x) := by
      rw [← H'.regular_apply,← H.regular_apply,V.regular_coeff,
        show c = _ from rfl,W.regular_coeff,← hu,LinearMap.comp_apply,
        LinearEquiv.coe_coe,u.symm_apply_apply]
    rcases hb with rfl|rfl
    · exact ⟨c,funext hc⟩
    refine ⟨H'.σ c,funext fun z => ?_⟩
    have h := hc (reverseWord z)
    rw [word_inv,word_inv,Point.inv_eval,Point.inv_eval] at h
    exact h
  rw [generates g] at ha
  rintro _ ⟨b,rfl⟩
  exact ha (show b ∈ (⊤ : Subalgebra L B) from Algebra.mem_top)

theorem word_range : (pull (word e P)).range = (pull (word e' P')).range :=
  le_antisymm (word_inclusion e P e' P' g g') (word_inclusion e' P' e P g' g)

theorem word_coordinates : ∃ φ : C ≃ₐ[L] B,
    ∀ (z : List (Letter d L)) (c : C), (word e P z).eval (φ c) = (word e' P' z).eval c := by
  let i := AlgEquiv.ofInjective _ (word_injective e P g)
  let j := AlgEquiv.ofInjective _ (word_injective e' P' g')
  let k := Subalgebra.equivOfEq _ _ (word_range e' P' e P g' g)
  refine ⟨(j.trans k).trans i.symm,fun z c => ?_⟩
  exact congrFun (congrArg Subtype.val (i.apply_symm_apply (k (j c)))) z

#print axioms word_range
#print axioms word_coordinates
end PhaseTwo.Manuscript.Forms.Comparison
