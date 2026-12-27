import PhaseTwo.HeightOrbit
import PhaseTwo.HeightBound

/-! # The transported orbit has the same weight bound, even on local rings -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {T : Type} [CommRing T] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
  (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))

variable [CharP L 2] [IsAlgClosed L] {F : (G.extendField L).Flag} (d : F.Data) {m : ℤ}

variable (g : L →ₐ[K] T) {u : (G.extendField L).Point T}
  (hu : ∀ t : Lˣ, Torsion t → ∃ s : Lˣ,
    u * transfer G g (toral d s) * u⁻¹ = base T (toral d t) ∧
      ∀ j : ℤ, g (↑(s^j) : L) = algebraMap L T (↑(t^j) : L))

include he hu

theorem aligned_weight {a : F.P} (ha : d.height a ≤ m) {x : S} (hx : x ∈ d.weight Y.rep a) :
    Y.rep.onTest T u (transport h g x) ∈ low d Y.rep m := by
  apply low_of_torsion d Y.rep ha
  intro t ht
  obtain ⟨s,hp,hs⟩ := hu t ht
  have hw : Y.rep.onPoints (toral d s) x = (↑(s^d.height a) : L) • x :=
    Flag.cocharacter_eig d hx d.twiceRho s
  let P := Y.rep.onTest T
  change P _ (P _ _) = _ • P _ _
  rw [← hp,← mul_apply_eq_comp,← map_mul,mul_assoc,inv_mul_cancel,mul_one,
    map_mul,mul_apply_eq_comp]
  rw [show P (transfer G g (toral d s)) (transport h g x) = _ from
      transport_point h he g (toral d s) x,hw,transport_smul,hs,map_smul]

theorem aligned_vector {x : S} (hx : x ∈ d.W Y.rep m) :
    Y.rep.onTest T u (transport h g x) ∈ low d Y.rep m := by
  let v := d.split Y.rep
  rw [← v.sum_proj x,map_sum,map_sum]
  apply Submodule.sum_mem
  intro a _
  by_cases ha : d.height a ≤ m
  · exact aligned_weight h he d g hu ha (v.weight_proj a x)
  have hp : v.proj a x = 0 := v.bound hx a (lt_of_not_ge ha)
  rw [hp,map_zero,map_zero]
  exact Submodule.zero_mem _

theorem aligned_moved {z : T ⊗[L] S} (hz : z ∈ moved h g (d.W Y.rep m)) :
    Y.rep.onTest T u z ∈ low d Y.rep m := by
  induction hz using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨x,hx,rfl⟩ := hz
    exact aligned_vector h he d g hu hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

omit hu

variable [Normal K L] [Algebra.FiniteType K A] [IsLocalRing T] [Ring.KrullDimLE 0 T]

theorem local_moved (red : G.Reductive) {z : T ⊗[L] S} (hz : z ∈ moved h g (d.W Y.rep m)) :
    z ∈ low d Y.rep m := by
  obtain ⟨a,ha⟩ := match_odd d red g
  have hw (v : (G.extendField L).Dual) (x) (hx : x ∈ d.W Y.rep m) :
      Y.rep.action v x ∈ d.W Y.rep m :=
    d.W_rational Y.rep ((G.extendField L).separating_of_smooth (red.extendField L).smooth) hx v
  have hf := aligned_moved h he d g ha (moved_stable h he hw g a⁻¹ hz)
  rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at hf

theorem local_coefficients (red : G.Reductive) {x : S} (hx : x ∈ d.W Y.rep m) (c : T →ₗ[L] L) :
    slice c (transport h g x) ∈ d.W Y.rep m := by
  intro p
  rw [← Representation.onTest_base_slice]
  have hw (v : (G.extendField L).Dual) (y) (hy : y ∈ d.W Y.rep m) :
      Y.rep.action v y ∈ d.W Y.rep m :=
    d.W_rational Y.rep ((G.extendField L).separating_of_smooth (red.extendField L).smooth) hy v
  exact local_moved h he d g red (test_mem h he hw g (base T p) hx) c

end
end PhaseTwo.HeightField
