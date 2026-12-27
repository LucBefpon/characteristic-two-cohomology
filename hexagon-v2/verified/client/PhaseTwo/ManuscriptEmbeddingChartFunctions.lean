import PhaseTwo.ManuscriptEmbeddingChartGroup

/-!
# Regularity of vector and operator valued functions on the group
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

theorem const_fun (v : V) : Lift.Regular (G := G) (fun _ => v) :=
  ⟨v ⊗ₜ[K] (1 : A),fun g => by rw [Bar.FiniteGroup.slice_simple,
    show g.eval.toLinearMap 1 = 1 from map_one g.eval,one_smul]⟩

theorem add_fun {u : G.Point K → V} (h : Lift.Regular v) (k : Lift.Regular u) :
    Lift.Regular (fun g => v g + u g) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨x+y,fun g => by dsimp only;rw [hx,hy,map_add]⟩

theorem sub_fun {u : G.Point K → V} (h : Lift.Regular v) (k : Lift.Regular u) :
    Lift.Regular (fun g => v g - u g) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨x-y,fun g => by dsimp only;rw [hx,hy,map_sub]⟩

theorem bilinear (l : V →ₗ[K] W →ₗ[K] Z) (h : Lift.Regular v) (k : Lift.Regular w) :
    Lift.Regular (fun g => l (v g) (w g)) := by
  obtain ⟨s,hs⟩ := h.expand
  have he : (fun g => l (v g) (w g)) =
      fun g => ∑ i ∈ s, g.eval i.2 • l i.1 (w g) := by
    ext g
    rw [hs,map_sum,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,LinearMap.smul_apply]
  rw [he]
  exact Lift.Regular.sum s _ fun i => (k.map _).smul _

theorem operator_regular [Module.Finite K V] {P : G.Point K → V →ₗ[K] W}
    (h : ∀ x, Lift.Regular (fun g => P g x)) : Lift.Regular P := by
  let b := Module.finBasis K V
  let L := fun i => (b.coord i).smulRightₗ (M := W)
  have he : P = fun g => ∑ i, L i (P g (b i)) := by
    funext g
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    conv_lhs => rw [← b.sum_repr x,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul];rfl
  rw [he]
  exact Lift.Regular.sum _ _ fun i => (h _).map (L i)

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
