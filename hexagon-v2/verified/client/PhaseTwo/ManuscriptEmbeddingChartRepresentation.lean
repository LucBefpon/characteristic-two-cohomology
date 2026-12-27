import PhaseTwo.ManuscriptEmbeddingChartPatch

/-!
# The regular action of the group of points gives a rational representation
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] {v : G.Point K → V} {w : G.Point K → W}
open Module

open CharTwo.Bar.FiniteGroup

theorem rational_representation (sep : G.separating) (H : G.Point K →* Module.End K V)
    (hr : ∀ x : V, Lift.Regular (fun g => H g x)) :
    ∃ W : G.Representation V, ∀ g x, W.onPoints g x = H g x := by
  have h (x : V) : ∃ z : V ⊗[K] A, ∀ g : G.Point K, slice g.eval.toLinearMap z = H g x := by
    obtain ⟨z,hz⟩ := hr x
    exact ⟨z,fun g => (hz g).symm⟩
  choose ρ hρ using h
  let D : V →ₗ[K] V ⊗[K] A := {
    toFun := ρ
    map_add' x y := sep.tensor fun g => by rw [hρ,map_add,map_add,hρ,hρ]
    map_smul' k x := sep.tensor fun g => by rw [hρ,map_smul,map_smul,hρ];rfl }
  have he (x : V) (g : G.Point K) : slice g.eval.toLinearMap (D x) = H g x := hρ x g
  have hc (x : V) : slice G.ε.toLinearMap (D x) = x :=
    (he x 1).trans (by rw [map_one]; rfl)
  have ha (x : V) : TensorProduct.map D LinearMap.id (D x) =
      (TensorProduct.assoc K V A A).symm (TensorProduct.map LinearMap.id G.Δ.toLinearMap (D x)) := by
    apply sep.tensor
    intro t
    apply sep.tensor
    intro g
    rw [Bar.FiniteGroup.slice_map,he,he,←mul_apply_eq_comp,←map_mul,←he]
    change Bar.FiniteGroup.slice (G.pointDual (g*t)).lin (D x) =
      Bar.FiniteGroup.slice (G.pointDual g).lin (Bar.FiniteGroup.slice (G.pointDual t).lin _)
    rw [map_mul,slice_coproduct]
  exact ⟨⟨D,hc,ha⟩,fun g x => he x g⟩

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

variable {L M N : Submodule K E} {T : Subalgebra K E} {b : E}

variable {a : G.Point K → E}
open Module

theorem System.representation [IsAlgClosed K] [Algebra.FiniteType K A] [Module.Finite K M]
    (h : System X M a) (sep : G.separating) (hl : Envelope X L) (hp : Pair T L M N b) :
    ∃ B : G.Representation (↥(M ^ finrank K M)), ∀ g x,
      B.onPoints g x = h.action hp.one g x := by
  obtain ⟨z,hz,h1,hs⟩ := h.lift hl hp
  obtain ⟨s,he⟩ := determinant (finBasis K M) hz
  have hn : (1 : G.Point K).eval s ≠ 0 := by rw [he,h1,map_one];exact one_ne_zero
  apply rational_representation sep
  intro x
  apply regular_patch _ _ _ hn
  simp_rw [he]
  exact h.local_orbit hp.one hz hs x

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
