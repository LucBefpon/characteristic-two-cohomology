import PhaseTwo.RepWeyl

/-!
# The moving Levi cascade in the ambient root datum

The two integral coroot pairings agree because a discrepancy produces
a nontrivial transvection in the finite normalizer quotient.
Consequently the Levi cascade expands the ambient Weyl involution.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {FL : L.Flag}
    {dL : FL.Data} {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem levi_pair (h : RootPosition d ι dL e w) {a : FL.P} (ha : a ∈ dL.roots) (x : FL.P) :
    Lattice.pair (e x) (d.coroot (e a)) = Lattice.pair x (dL.coroot a) := by
  have hb := ((h.positive a).mp ha).1
  let v := (e.symm.trans ((reflEquiv dL a ha).trans e)).toLinearMap
  have hv : v ∈ F.normalizerMaps := by
    obtain ⟨n,hn⟩ := dL.reflection_normalizes a ha
    exact ⟨ι.point n,h.matches.push (w := reflEquiv dL a ha) hn⟩
  have he (i : FL.P) : v (e i) = e (dL.rootReflection a i) := by
    change e (dL.rootReflection a (e.symm (e i))) = _
    rw [e.symm_apply_apply]
  let u := d.rootReflection (e a) * v
  have hu : u ∈ F.normalizerMaps :=
    F.normalizerMaps.mul_mem (d.reflection_normalizes _ hb) hv
  have hua : u (e a) = e a := by
    change d.rootReflection (e a) (v (e a)) = _
    rw [he,dL.reflection_neg _ ha,map_neg,map_neg,d.reflection_neg _ hb,neg_neg]
  have hux : u (e x) = e x +
      (Lattice.pair x (dL.coroot a) - Lattice.pair (e x) (d.coroot (e a))) • e a := by
    change d.rootReflection (e a) (v (e x)) = _
    rw [he,dL.reflection_apply,map_sub,map_smul,map_sub,map_smul,d.reflection_neg _ hb,
      smul_neg,sub_neg_eq_add,d.reflection_apply,sub_smul,sub_add_eq_add_sub,add_sub_assoc]
  exact (sub_eq_zero.mp (no_transvection hu hua hux ((d.positive _).mp hb).1)).symm

def levi_cascade (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P) : Finset F.P :=
  dL.cascade.map e.toEquiv.toEmbedding

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cascade_push (h : RootPosition d ι dL e w)
    (hc : InvolutionCascade dL dL.w₀ dL.cascade) :
    InvolutionCascade d w (levi_cascade dL e) where
  sub := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    exact ((h.positive a).mp (hc.sub ha)).1
  orth := by
    intro i hi j hj hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
    exact (levi_pair h (hc.sub hb) a).trans (hc.orth _ ha _ hb
      (fun he => hne (congrArg e he)))
  strong := by
    intro i hi j hj hne hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
    apply hc.strong _ ha _ hb (fun he => hne (congrArg e he))
    apply (h.signed _).mpr
    rw [map_add,map_add,((h.positive a).mp (hc.sub ha)).2,
      ((h.positive b).mp (hc.sub hb)).2,neg_add]
    exact ⟨hs,rfl⟩
  expand := by
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← h.longest,← map_sub,hc.expand,map_sum,levi_cascade,Finset.sum_map]
    refine Finset.sum_congr rfl fun i hi => ?_
    change e _ = Lattice.pair (e y) (d.coroot (e i)) • e i
    rw [map_smul,levi_pair h (hc.sub hi)]


end PhaseTwo.Rep
