import PhaseTwo.CentralCocycleRegular

/-!
# Vanishing of first regular cohomology of costandard modules

Evaluation at the identity reduces the cocycle to a scalar function on
the negative Borel. Correcting it by one constant gives a regular
section which splits the original cocycle.
-/

noncomputable section
namespace PhaseTwo.CentralCocycle
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem sections_split (red : G.Reductive) {i : F.P} (hi : d.Dominant i)
    (b : G.Point K → d.nabla i) (hr : RegularFamily G b)
    (hh : ∀ g k, b (g*k) = b g + inducedAct d.weights i g (b k)) :
    ∃ v : d.nabla i, ∀ g, b g = inducedAct d.weights i g v - v := by
  let e (g : G.Point K) := (b g).val 1
  have hm (g k : G.Point K) : e (g*k) = e g + (b k).val g⁻¹ := by
    unfold e
    rw [hh]
    change _ + (b k).val (g⁻¹*1) = _
    rw [mul_one]
  have he : BorelLaw d i e := by
    refine ⟨hr ((LinearMap.proj (1 : G.Point K)).comp (d.nabla i).subtype),?_,?_,?_⟩
    · have h := hm 1 1
      rw [one_mul,inv_one] at h
      exact (add_eq_left.mp h.symm)
    · intro u hu g
      rw [hm]
      simpa only [one_mul] using congrArg (e u + ·) ((b g).property.2.1 1 u hu)
    · intro t g
      rw [hm,← F.T.χ_apply]
      have h := (b g).property.2.2 1 (F.T.τ t) ⟨t,rfl⟩
      rw [one_mul] at h
      exact congrArg (e (F.T.τ t) + ·) h
  obtain ⟨c,hc⟩ := he.torus_split
  obtain ⟨a,ha⟩ := he.regular
  have hv : (fun y : G.Point K => e y⁻¹ - c) ∈ d.nabla i := by
    refine ⟨⟨G.σ a - algebraMap K A c,funext fun y => ?_⟩,fun y u hu => ?_,fun y t ht => ?_⟩
    · change y.eval _ = _
      rw [map_sub,← Point.inv_eval,ha,y.eval.commutes]
      rfl
    · change e (y*u⁻¹)⁻¹ - c = e y⁻¹ - c
      rw [mul_inv_rev,inv_inv,he.lower u hu,he.lower_zero red hi hu,zero_add]
    · obtain ⟨s,rfl⟩ := ht
      change e _ - c = F.T.χ i (F.T.τ s) * _
      rw [mul_inv_rev,inv_inv,he.torus,hc,F.T.χ_apply]
      ring
  refine ⟨⟨_,hv⟩,fun g => Subtype.ext (funext fun y => ?_)⟩
  change (b g).val y = (e (g⁻¹*y)⁻¹ - c) - (e y⁻¹ - c)
  rw [mul_inv_rev,inv_inv,hm,inv_inv]
  abel

end PhaseTwo.CentralCocycle
