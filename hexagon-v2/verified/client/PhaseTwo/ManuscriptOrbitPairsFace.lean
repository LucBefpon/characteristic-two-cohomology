import PhaseTwo.ManuscriptOrbitPairs
import PhaseTwo.ManuscriptOrbitCommon

/-!
# Obstructions and actual open faces

If an anti-fixed lattice grows, any obstruction whose root remains
fixed persists. Indeed its exchanged pair is recovered from the fixed
sum and the anti-fixed difference. This avoids a choice of rank-two
conjugations in identifying the open face.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span

universe v
variable {I J : Finset F.P} {x : Null G} {red : G.Reductive}
    {u : F.P ≃ₗ[ℤ] F.P}

theorem involutive_lift (red : G.Reductive) (d : F.Data) (hw : Function.Involutive w)
    (hm : w.toLinearMap ∈ F.normalizerMaps) :
    ∃ n : G.Point K, F.Implements n w.toLinearMap ∧ n^2 = 1 := by
  obtain ⟨n,hn⟩ := hm
  change F.Implements n w.toLinearMap at hn
  have ht : n^2 ∈ F.T.τ.range := by
    rw [sq]
    apply torus_of_id red d
    have he : w.toLinearMap * w.toLinearMap = 1 := LinearMap.ext hw
    rw [← he]
    exact hn.mul hn
  obtain ⟨s,hs,he⟩ := F.T.pow_surjective (M := 2) (by decide) ht
  have hs' : n⁻¹ * s * n ∈ F.T.τ.range := by
    obtain ⟨t,rfl⟩ := hs
    obtain ⟨v,hv,_⟩ := hn t
    exact ⟨v,hv.symm⟩
  have hc : n⁻¹ * s * n = s := by
    apply torus_square_injective F.T hs' hs
    rw [← conjugate_at n s,← map_pow,he,conjugate_at,sq]
    group
  have hc' : Commute n s := by
    have ht := congrArg (n * ·) hc
    rw [mul_assoc n⁻¹,mul_inv_cancel_left] at ht
    exact ht.symm
  refine ⟨n*s⁻¹,implements_mul_torus hn (F.T.τ.range.inv_mem hs),?_⟩
  rw [hc'.inv_right.mul_pow,inv_pow,he,mul_inv_cancel]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem omega_persists (hw : Function.Involutive w) (hle : antiFixed w ≤ antiFixed u)
    {a : F.P} (ha : a ∈ Omega d w) (hf : u a = a) : a ∈ Omega d u := by
  obtain ⟨hfix,b,hb,he,hm,hn⟩ := (mem_Omega d).mp ha
  have hd : b - w b ∈ antiFixed u := hle (by rw [mem_antiFixed,map_sub,hw,neg_sub])
  rw [mem_antiFixed,map_sub] at hd
  rw [he,map_add] at hf
  have h : u b = w b := by
    funext i
    have h₁ := congrFun hd i
    have h₂ := congrFun hf i
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply] at h₁ h₂
    omega
  refine (mem_Omega d).mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfix).1,?_⟩,
    b,hb,?_,hm,?_⟩
  · rwa [he,map_add]
  · rwa [h]
  rwa [h]

theorem open_subset (hi : OppositionStable d I)
    (hx : FaceConclusion.{v} red d I (lieAct red x) (lieU red x))
    (hj : OppositionStable d J) (he : antiFixed w = faceLattice d J)
    (hc : IsConj (expPoint red x).val n) (hn : F.Implements n w.toLinearMap) :
    I ⊆ J := by
  obtain ⟨f⟩ := (CharTwo.theoremB K G red F d).cohomology_weights.upper
  obtain ⟨h,hd,e,_⟩ := reductive_root_hypotheses d red
  have hδ := deltaFace_mem_face h hd (h.opposes e) hj
  let i : d.Λ := ⟨deltaFace d J,face_le_Λ d J hδ.1⟩
  have hw : w i.val = -i.val := (mem_antiFixed _ _).mp (he.symm.le (face_subset_faceLattice d J hδ.1))
  have hn' := (invol_iff _).mpr (conjugate_inv ((invol_iff _).mp (expPoint red x).property) hc)
  let z := psiPoint red ⟨n,hn'⟩
  have hz : (expPoint red z).val = n := congrArg Subtype.val (expPoint_psiPoint red ⟨n,hn'⟩)
  have hle : coneIdeal x ≤ coneIdeal z := on_le red (On.orbit (by rw [hz]; exact hc))
  have ht := detected_weight red f i z (by rw [hz]; exact hn) hw
  have hm : i ∈ lieWeights red f (coneIdeal x) := fun e => ht (hle e)
  rw [lie_weights_orbit,hx.survives f] at hm
  intro a ha
  by_contra hne
  have hz' : Lattice.pair (deltaFace d J) (d.coroot a) = 0 := (mem_face.mp hm).2 a ha
  have hp := hδ.2 a (Finset.mem_sdiff.mpr ⟨hi.1 ha,hne⟩)
  omega

end PhaseTwo.ManuscriptOrbit
