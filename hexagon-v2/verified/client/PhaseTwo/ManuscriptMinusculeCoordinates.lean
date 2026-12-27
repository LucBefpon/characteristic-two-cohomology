import PhaseTwo.ManuscriptMinusculeSigned

/-!
# Equivariance of signed coordinates and comparison with the big cell formula
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b μ lam ν : F.P} {x y f : A}

open CharTwo.Extension2C.ParabolicSubalgebra
variable {w : Module.End ℤ F.P} {g : G.Point K} {i j : ↥d.signedRoots}

def signedC (hp : Pinned p) (i : ↥d.signedRoots) : G.Q :=
  G.model.linear (coord hp i)

def pos (i : ↥d.roots) : ↥d.signedRoots := ⟨i.val,positive_signed i.property⟩

theorem signedC_pos (hp : Pinned p) (i : ↥d.roots) : signedC hp (pos i) = c hp i := by
  unfold signedC c
  congr 1
  apply LinearMap.ext
  intro v
  let u := (VminusEquiv hp.red F d hp.spaces).symm (mkVminus F v)
  let y (j : ↥d.roots) := (p.root j.val j.property).minus.vector
  have hv : v - Fintype.linearCombination K y u ∈ borelLie F := by
    rw [← Submodule.ker_mkQ (borelLie F),LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr ((VminusEquiv hp.red F d hp.spaces).apply_symm_apply _).symm
  have he := borelLie_weightProj_neg_zero hp.red F d hv i.property
  have hinj : Function.Injective (fun j : ↥d.roots => -j.val) :=
    fun _ _ h => Subtype.ext (neg_injective h)
  rw [map_sub,d.orbit_proj_same hinj (fun j => (p.root j.val j.property).minus.vector_weight)] at he
  have hs := (coord_spec hp (pos i) v).symm.trans (sub_eq_zero.mp he)
  change coord hp (pos i) v • rootVec p i.val _ = u i • y i at hs
  rw [rootVec_of_pos p i.property] at hs
  exact smul_left_injective K (hp.spaces.minus_nonzero i.property) hs

theorem moved (hp : Pinned p) (hw : w ∈ d.reflections) (hg : F.Implements g w)
    (h : Permutes p g w) (he : w i.val = j.val) (v : G.lie) :
    G.model.atVector (localAd g⁻¹ v) (signedC hp i) = G.model.atVector v (signedC hp j) := by
  have ht := project hw hg (-i.val) (localAd g⁻¹ v)
  rw [map_neg,he,← localAd_mul,mul_inv_cancel,localAd_one,coord_spec hp j,coord_spec hp i,
    map_smul,h.at_root i.property j.property he] at ht
  rw [signedC,signedC,Restricted.atVector_linear,Restricted.atVector_linear]
  exact smul_left_injective K (rootVec_ne p hp.spaces j.property) ht.symm

end
end PhaseTwo.ManuscriptMinuscule
