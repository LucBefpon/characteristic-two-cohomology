import PhaseTwo.ManuscriptPicardCanonical

/-!
# Transport of the determinant presentation through a change of coordinates
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical
open Module CharTwo CharTwo.AffineGroup.OrbitRank
open _root_.PhaseTwo.ManuscriptVolume _root_.PhaseTwo.OrbitFieldGradedLocal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K R A ι : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {p : R →ₐ[K] K} {f : R →ₐ[K] A}

variable {S : Type} [CommRing S] [Algebra K S]

theorem equiv_tangent (e : S ≃ₐ[K] R) (p : R →ₐ[K] K) :
    finrank K (tangentSpace (p.comp e.toAlgHom)) = finrank K (tangentSpace p) := by
  let l := differential e.toAlgHom p
  have hl : Function.Bijective l := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply LinearMap.ext
      intro r
      obtain ⟨s,rfl⟩ := e.surjective r
      exact DFunLike.congr_fun (congrArg Subtype.val he) s
    intro v
    let u := v.val.comp e.symm.toAlgHom.toLinearMap
    have hu : u ∈ tangentSpace p := by
      intro x y
      change v.val (e.symm (x*y)) = p x * v.val (e.symm y) + p y * v.val (e.symm x)
      rw [map_mul,v.property,AlgHom.comp_apply,AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, e.apply_symm_apply,e.apply_symm_apply]
    refine ⟨⟨u,hu⟩,Subtype.ext (LinearMap.ext fun s => ?_)⟩
    change v.val (e.symm (e s)) = _
    rw [e.symm_apply_apply]
  exact (LinearEquiv.ofBijective l hl).finrank_eq.symm

variable [Fintype ι] {J : (ι → R) → A}

theorem Frame.pull (h : Frame f J) (e : S ≃ₐ[K] R) :
    Frame (f.comp e.toAlgHom) (fun s => J (e ∘ s)) := by
  have he (s : ι → S) (i : ι) (x : S) :
      e ∘ Function.update s i x = Function.update (e ∘ s) i (e x) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  refine ⟨⟨?_,?_,?_,?_⟩,fun g => ?_,fun g => ?_⟩
  · intro s i a b
    rw [he,he,he,map_add,h.add]
  · intro s i a b
    rw [he,he,he,map_mul,h.mul]
    rfl
  · intro s i a
    rw [he,e.commutes,h.constant]
  · intro s i j hij
    rw [he]
    exact h.repeat' _ _ _ hij
  · exact (equiv_tangent e (g.comp f)).trans (h.dimension g)
  obtain ⟨t,ht⟩ := h.nonvanishing g
  exact ⟨e.symm ∘ t,by rwa [show e ∘ (e.symm ∘ t) = t from
    funext fun i => e.apply_symm_apply (t i)]⟩

end PhaseTwo.ManuscriptPicard
