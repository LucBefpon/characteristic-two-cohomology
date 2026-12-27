import TFBridgeAxis
import TFBridgeSwitch

/-! # The sign change on the actual weight lattice

Diagonal action on the hyperbolic slots and maximality identify the
ground-point torus. The prescribed special matrix therefore lifts to a
normalizer, and the released reflection theorem applies to its action.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
    {π : G.Hom (special K n alt)} {F : G.Flag} {g : G.Point K}

def Diagonal (x : (special K n alt).Point K) : Prop :=
  ∀ i b, ∃ s : K, (toMatrix x).mulVec (slot K alt i b) = s • slot K alt i b

theorem diagonal_commute {x y : (special K n alt).Point K}
    (hx : Diagonal x) (hy : Diagonal y) : x*y = y*x := by
  apply AxisImage.slot_ext
  intro i b
  obtain ⟨s,hs⟩ := hx i b
  obtain ⟨t,ht⟩ := hy i b
  rw [map_mul,map_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ht,hs,
    Matrix.mulVec_smul,Matrix.mulVec_smul,hs,ht,smul_comm]

theorem conjugate_slot {x y : (special K n alt).Point K}
    (hy : Swaps r (toMatrix y)) (i : Fin n) (b : Bool) {s : K}
    (hx : (toMatrix x).mulVec (slot K alt i (turn r i b)) = s • slot K alt i (turn r i b)) :
    (toMatrix (y⁻¹*x*y)).mulVec (slot K alt i b) = s • slot K alt i b := by
  rw [swaps_inv hy,map_mul,map_mul,← Matrix.mulVec_mulVec,hy,← Matrix.mulVec_mulVec,
    hx,Matrix.mulVec_smul,hy,turn_twice]

theorem swaps_unique (a : Axis π) {g' : G.Point K}
    (h : Swaps r (toMatrix (π.point g))) (h' : Swaps r (toMatrix (π.point g'))) :
    g = g' :=
  ground_injective a (AxisImage.slot_ext fun i b => (h i b).trans (h' i b).symm)

theorem label_unique [Infinite K] (a : Axis π) {g' : G.Point K} {w w' : F.P ≃ₗ[ℤ] F.P}
    (h : Swaps r (toMatrix (π.point g))) (h' : Swaps r (toMatrix (π.point g')))
    (hw : F.Implements g w.toLinearMap) (hw' : F.Implements g' w'.toLinearMap) :
    w = w' := by
  rw [swaps_unique a h h'] at hw
  exact LinearEquiv.ext fun x => DFunLike.congr_fun (hw.unique hw') x

variable [IsAlgClosed K]

theorem signed_slot {w : F.P ≃ₗ[ℤ] F.P} (h : Swaps r (toMatrix (π.point g)))
    (hw : F.Implements g w.toLinearMap) (t : TorusPoints K F.rank) (i : Fin n) (b : Bool)
    {s : K} (hx : (toMatrix (π.point (F.T.τ t))).mulVec (slot K alt i (turn r i b)) =
      s • slot K alt i (turn r i b)) :
    (toMatrix (π.point (F.T.τ (torusAct w.toLinearMap t)))).mulVec (slot K alt i b) =
      s • slot K alt i b := by
  rw [← implements_torusAct hw,map_mul π.point,map_mul π.point,map_inv π.point]
  exact conjugate_slot h i b hx

variable [Algebra.FiniteType K A]

theorem diagonal_iff (a : Axis π) (red : G.Reductive)
    (diag : ∀ t, Diagonal (π.point (F.T.τ t))) (x : G.Point K) :
    x ∈ F.T.τ.range ↔ Diagonal (π.point x) := by
  constructor
  · rintro ⟨t,rfl⟩
    exact diag t
  intro hx
  apply _root_.PhaseTwo.Rep.fixed_maximal red F.maximal
  intro t
  apply ground_injective a
  rw [map_mul,map_mul]
  exact diagonal_commute hx (diag t)

/-- The chosen lift is involutive, with the required Weyl property for
any compatible root data on this flag. -/
theorem normalizer (a : Axis π) (red : G.Reductive) (hp : CentralIsogeny π)
    (diag : ∀ t, Diagonal (π.point (F.T.τ t))) (hr : r ≤ n) (he : alt = true → Even r) :
    ∃ (g : G.Point K) (w : F.P ≃ₗ[ℤ] F.P),
      Swaps r (toMatrix (π.point g)) ∧ g⁻¹ = g ∧ F.Implements g w.toLinearMap ∧
      ∀ d : F.Data, WeylInvolution d w ∧ w.toLinearMap ∈ d.reflections := by
  obtain ⟨z,hz⟩ := special_swaps (K := K) hr he
  obtain ⟨g,rfl⟩ := hp.point_surjective z
  have hi : g⁻¹ = g := ground_injective a (by rw [map_inv,swaps_inv hz])
  have hc (x : G.Point K) (hx : x ∈ F.T.τ.range) : g⁻¹*x*g ∈ F.T.τ.range := by
    rw [diagonal_iff a red diag,map_mul,map_mul,map_inv]
    intro i b
    obtain ⟨s,hs⟩ := (diagonal_iff a red diag x).mp hx i (turn r i b)
    exact ⟨s,conjugate_slot hz i b hs⟩
  have hn (x : G.Point K) : x ∈ F.T.τ.range ↔ g⁻¹*x*g ∈ F.T.τ.range := by
    refine ⟨hc x,fun hx => ?_⟩
    have h := hc _ hx
    have hgg : g * g = 1 := by nth_rw 1 [← hi]; exact inv_mul_cancel g
    rw [hi,← mul_assoc,← mul_assoc,hgg,one_mul,mul_assoc,hgg,mul_one] at h
    exact h
  obtain ⟨w,hw,_⟩ := F.normalizer_action hn
  exact ⟨g,w,hz,hi,hw,fun d => ⟨_root_.PhaseTwo.Rep.weyl_of_normalizer red d hw hi,
    _root_.PhaseTwo.Rep.normalizer_reflections red d hw⟩⟩

#print axioms swaps_unique
#print axioms label_unique
#print axioms signed_slot
#print axioms diagonal_iff
#print axioms normalizer
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
