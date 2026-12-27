import PhaseTwo.UpperFieldFixed
import PhaseTwo.UpperFieldRecognition

/-!
# Geometrically unipotent smooth connected closed subgroups over the ground field

The triangular criterion over an algebraically closed field produces
fixed vectors for the extended test action. Taking coefficients gives
an invariant vector over the original field.
-/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
variable {L : Type} [Field L] [Algebra K L] {M : Type} [AddCommGroup M] [Module K M]
    (V : G.Representation M)
open Representation

theorem fixed_descent [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (h : SmoothUnipotent (v.scalarExtension L)) (u :
      (G.extendField L).Unipotent ((v.scalarExtension L).point (R := L)).range) :
    H.FixedVectors := by
  intro M _ _ _ _ W
  let π := (W.onTest L).comp (H.restrictPoint L L).toMonoidHom
  obtain ⟨n,hn⟩ := Vertex.unipotent_exponent (G.extendField L)
  have hp : ∀ g, π g ^ (2^n : ℕ) = 1 := by
    intro g
    have hm : g ^ (2^n : ℕ) = 1 := h.closed.injective
      (by rw [map_pow,hn _ (u _ ⟨g,rfl⟩),map_one])
    rw [← map_pow,hm,map_one]
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  obtain ⟨p,hp'⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  let : Nontrivial (L ⊗[K] M) := ⟨⟨(1:L) ⊗ₜ[K] x,0,by
    intro e
    apply hx
    simpa only [slice_tmul,hp',one_smul,map_zero] using congrArg (slice p) e⟩⟩
  obtain ⟨m,hm,he⟩ := Symbol.unipotent_fixed hp
  have hn' : ∃ b : L →ₗ[K] K, slice b m ≠ 0 := by
    by_contra! hz
    exact hm (slice_ext fun b => (hz b).trans (map_zero _).symm)
  obtain ⟨b,hb⟩ := hn'
  exact ⟨_,hb,slice_fixed W h.sep he b⟩

theorem connected_descent (h : (G.extendField L).SchemeConnected) : G.SchemeConnected := by
  let i := Scalar.incl K L A
  have hi : Function.Injective i := (Scalar.Extends.original K L A).injective
  intro e he
  rcases h (i e) (he.map i) with h'|h'
  · exact Or.inl (hi (h'.trans (map_zero i).symm))
  exact Or.inr (hi (h'.trans (map_one i).symm))

theorem SmoothUnipotent.descend [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (h : SmoothUnipotent (v.scalarExtension L)) (s : (G.extendField L).separating) :
    SmoothUnipotent v :=
  ⟨closed_descent h.closed,Smooth.descend (G := H) (L := L) h.smooth,connected_descent h.connected,
    fixed_descent h ((h.closed.fixed_iff_ground s h.sep).mp h.fixed)⟩

end PhaseTwo.UpperField
