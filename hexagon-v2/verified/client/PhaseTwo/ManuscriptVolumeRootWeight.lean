import PhaseTwo.ManuscriptVolumeRootOutside
import PhaseTwo.ManuscriptOrbitDegree

/-!
# The degree of the determinant and the additive defect
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open CharTwo.Vertex CharTwo.Highest CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart Module
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

/-- The number of additive factors in the Lie fiber of the moving Levi. -/
def additive (dL : FL.Data) : ℕ :=
  dL.r - finrank (ZMod 2) (dL.orbitPsi (ZMod 2)).range

def deg (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P) : F.P →+ ℤ where
  toFun a := dL.degree (e.symm a)
  map_zero' := by rw [map_zero,degree_zero]
  map_add' a b := by rw [map_add,degree_add]

omit [Algebra.FiniteType K A] in
theorem deg_root (redL : L.Reductive) (ha : a ∈ levi_cascade dL e) : deg dL e a = 2 := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  change dL.degree (e.symm (e i)) = 2
  obtain ⟨_,_,ex,⟨r⟩⟩ := reductive_root_hypotheses dL redL
  rw [e.symm_apply_apply,ex.degree_root r.involutive _ hi]

omit [Algebra.FiniteType K A] in
theorem deg_even (redL : L.Reductive) (ha : a ∈ Submodule.span ℤ (levi_cascade dL e : Set F.P)) :
    ∃ z : ℤ, deg dL e a = 2*z := by
  induction ha using Submodule.span_induction with
  | mem i hi => exact ⟨1,by rw [deg_root redL hi,mul_one]⟩
  | zero => exact ⟨0,by rw [map_zero,mul_zero]⟩
  | add x y _ _ h k =>
    obtain ⟨s,hs⟩ := h
    obtain ⟨t,ht⟩ := k
    exact ⟨s+t,by rw [map_add,hs,ht,mul_add]⟩
  | smul r x _ h =>
    obtain ⟨s,hs⟩ := h
    exact ⟨r*s,by rw [map_zsmul,hs,zsmul_eq_mul,Int.cast_id,mul_left_comm]⟩

theorem degree_det (red : G.Reductive) (redL : L.Reductive) (hι : IsLevi ι)
    (hj : OppositionStable d J)
    (hw : ∀ hs : d.RootSupport, ∀ a, w a = d.w₀ (w_J hs hj.1 a))
    (hf : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    (h : RootPosition d ι dL e w) :
    d.degree (deltaFace d J) = 2 * (d.degree (deltaFace d J) / 2) ∧
    deg dL e (∑ i : outside d J dL e, i.val) + 2 * (finrank K (dL.orbitPsi K).range : ℤ) =
      2 * (d.degree (deltaFace d J) / 2 - additive dL) := by
  obtain ⟨hs,hd,_⟩ := reductive_root_hypotheses d red
  obtain ⟨hu,_,ex,⟨r⟩⟩ := reductive_root_hypotheses dL redL
  let p := d.orderSectionData red
  have hc := cascade_push h (InvolutionCascade.of_w₀ hu.signed ex)
  have ht := delta_span hs hd p.opposes p.representative hj (hw hs) hc
  have he : deg dL e (deltaFace d J) = d.degree (deltaFace d J) :=
    (moving_degree red redL hι h ⟨_,(deltaFace_mem_face hs hd p.opposes hj).1.1⟩
      ((mem_antiFixed w _).mp (negative h ht))).2
  obtain ⟨m,hm⟩ := deg_even redL ht
  rw [he] at hm
  have hb := congrArg (deg dL e) (outside_sum h hf)
  have hc' : (levi_cascade dL e).card = dL.r := by
    rw [levi_cascade,Finset.card_map,ex.rank r.involutive]
  have hsum : deg dL e (∑ i ∈ levi_cascade dL e, i) = (dL.r : ℤ)*2 := by
    rw [map_sum,Finset.sum_congr (s₂ := levi_cascade dL e)
    (g := fun _ => (2:ℤ)) rfl (fun _ hi => deg_root redL hi),Finset.sum_const,
    hc',nsmul_eq_mul]
  rw [map_add,he,hsum] at hb
  have hle := LinearMap.finrank_range_le (dL.orbitPsi (ZMod 2))
  rw [finrank_pi,Fintype.card_coe,ex.rank r.involutive] at hle
  rw [dL.orbitPsi_rank K,additive]
  omega

end
end PhaseTwo.ManuscriptVolume
