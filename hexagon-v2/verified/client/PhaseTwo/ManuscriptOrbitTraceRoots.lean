import PhaseTwo.ACChain
import Extension.OrbitGeometry

/-!
# Simple roots of a group of defect zero

A binary relation on the simple roots is stable under opposition because
the difference with its longest translate has even simple coefficients.
After division by two, the relation therefore gives an anti-fixed
character. Defect zero places this character in the root lattice.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Trace

open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open CharTwo.ExtensionA204.IntegrationDischarge
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def roots (d : F.Data) : (Node d → ℤ) →ₗ[ℤ] F.P :=
  Fintype.linearCombination ℤ (fun i : Node d => i.val)

section
omit [CharP K 2] [Algebra.FiniteType K A]

omit [IsAlgClosed K] in
theorem roots_apply (u : Node d → ℤ) : roots d u = ∑ i, u i • i.val :=
  Fintype.linearCombination_apply _ _ _

theorem roots_injective (hs : d.RootSupport) : Function.Injective (roots d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  rw [roots_apply] at hu
  exact funext (rootSum_eq_zero hs hu)

omit [IsAlgClosed K] in
theorem opposition_sum (o : d.Opposes) (hw : d.InvolutiveLongest) (u : Node d → ℤ) :
    d.w₀ (roots d u) = -roots d (u ∘ opp o hw) := by
  let p := (opp_involutive o hw).toPerm
  let g : Node d → F.P := fun i => u (opp o hw i) • i.val
  rw [roots_apply,roots_apply]
  change _ = -∑ i, g i
  rw [← Equiv.sum_comp p g,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = -(u (opp o hw (opp o hw i)) • -d.w₀ i.val)
  rw [opp_involutive o hw i,map_zsmul,smul_neg,neg_neg]

theorem difference (hs : d.RootSupport) (hd : d.NoDouble) (e : d.Expansion) (a : F.P) :
    a - d.w₀ a ∈ (roots d).range := by
  rw [e]
  refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
  obtain ⟨u,_,hu,_⟩ := root_coords hs hd (d.recursion.subset hb)
  exact ⟨u,by rw [roots_apply]; exact hu⟩

theorem saturated_roots (hs : d.RootSupport) (hd : d.NoDouble) (e : d.Expansion)
    (hw : d.InvolutiveLongest) (hf : d.f = 0) (u : Node d → ℤ)
    (hu : ∀ i, 0 ≤ u i ∧ u i < 2) (x : F.P) (he : roots d u = x+x) : ∀ i, u i = 0 := by
  let o := hs.opposes e
  obtain ⟨q,hq⟩ := difference hs hd e x
  have hq' : u + u ∘ opp o hw = q+q := by
    apply roots_injective hs
    rw [map_add,← sub_neg_eq_add,← opposition_sum o hw u,map_add,hq,he,map_add]
    abel
  have hu' : u ∘ opp o hw = u := by
    funext i
    have h := congrFun hq' i
    change u i + u (opp o hw i) = q i + q i at h
    change u (opp o hw i) = u i
    have := hu i
    have := hu (opp o hw i)
    omega
  have hx : d.w₀ x = -x := by
    have hm := opposition_sum o hw u
    rw [hu',he,map_add] at hm
    funext i
    have h := congrFun hm i
    simp only [Pi.neg_apply,Pi.add_apply] at h ⊢
    omega
  have hmem : x ∈ d.Γ := (d.mem_Γ _).mpr (by rw [hx,neg_neg])
  rw [← hw.orbit_surjective_iff.mp hf] at hmem
  obtain ⟨a,rfl⟩ := hmem
  obtain ⟨r,hr⟩ := difference hs hd e a
  have h : u = r+r := roots_injective hs (by rw [map_add,hr]; exact he)
  intro i
  have hi := congrFun h i
  change u i = r i + r i at hi
  have := hu i
  omega

theorem binary_roots (hs : d.RootSupport) (hd : d.NoDouble) (e : d.Expansion)
    (hw : d.InvolutiveLongest) (hf : d.f = 0) :
    LinearIndependent (ZMod 2) (fun i : Node d => OrbitLattice.reduce i.val) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  let u := fun j => ((c j).val : ℤ)
  have hu (j) : (u j : ZMod 2) = c j := by simp [u]
  have h : OrbitLattice.reduce (roots d u) = 0 := by
    refine Eq.trans ?_ hc
    funext j
    simp only [OrbitLattice.reduce,roots_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Int.cast_sum,Int.cast_mul,hu]
  obtain ⟨x,hx⟩ := (OrbitLattice.reduce_zero _).mp h
  have h' (i) : 0 ≤ u i ∧ u i < 2 := by
    have := (c i).val_lt
    dsimp only [u]
    omega
  rw [← hu i,saturated_roots hs hd e hw hf u h' x hx i,Int.cast_zero]

end

omit [Algebra.FiniteType K A] in
theorem independent_roots (hs : d.RootSupport) (hd : d.NoDouble) (e : d.Expansion)
    (hw : d.InvolutiveLongest) (hf : d.f = 0) :
    LinearIndependent K (fun i : Node d => fun j => (i.val j : K)) := by
  let : Algebra (ZMod 2) K := (ZMod.castHom (dvd_refl 2) K).toAlgebra
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp
  intro f
  refine Fintype.linearIndependent_iff.mp (binary_roots hs hd e hw hf) (fun j => f (c j)) ?_ i
  funext k
  have h := congrArg f (congrFun hc k)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_zero] at h ⊢
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  change f (c j) * (j.val k : ZMod 2) = f (c j * (j.val k : K))
  rw [mul_comm (c j),← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,mul_comm]

end PhaseTwo.ManuscriptOrbit.Trace
