import PhaseTwo.ManuscriptPicardLattice
import PhaseTwo.ManuscriptOrdinaryLattice
import PhaseTwo.RepOpenLabel
import CharTwo.VertexHaarParity

/-!
# Testing the factors on the simply connected cover

The reduced stabilizer forces every right weight to be anti-invariant.
The rank-one curves give the missing evenness, which places all weights
in the integral image of the difference map. The ordinary orbit test
now gives membership in the normalized orbit algebra.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood

variable {A : Type} [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive} {x : Null G}

set_option synthInstance.maxHeartbeats 180000

open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Models
open _root_.PhaseTwo.ManuscriptStabilizer

variable {a : A} {i : F.P} {v : G.lie}

theorem fixed (ha : RegularSquare red x a) : RightFixed (expPoint red x).val a := by
  let := red.domain
  let := G.coordinate_char
  obtain ⟨b,hb⟩ := ha
  have hf := (image_mem red x b).1
  rw [(group_model red x).stabilizer] at hf
  have h := (involution_invariant red.smooth (expPoint red x).property _).mp hf
  rw [hb] at h
  intro g hg
  apply frobenius_inj A 2
  change G.rightPull g a ^ 2 = a ^ 2
  rw [← map_pow]
  exact h g hg

omit [Algebra.FiniteType K A] in
theorem anti (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ha : RightFixed n a)
    (h : d.rightSplit.proj i a ≠ 0) : w i = -i := by
  have h' : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  obtain ⟨s,π,hπ,hker,he⟩ := fixed_quotient hn (action_involutive hn h')
  rw [← hker]
  by_contra hz
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hz
  have hm : (subtorus F.T hπ).τ t ∈ fixed_torus F n := he ▸ (show _ ∈
    (subtorus F.T hπ).τ.range from ⟨t,rfl⟩)
  have hc := fixed_iff.mp hm.2
  rw [h',subtorus_at] at hc
  have hp := d.rightSplit.torus_proj (show F.T.τ (pullPoints K π t) ∈ F.T.τ.range
    from ⟨_,rfl⟩) i a
  rw [ha _ hc] at hp
  change _ = F.T.χ i (F.T.τ (pullPoints K π t)) • _ at hp
  rw [F.T.χ_apply,character_pull] at hp
  apply ht
  rw [character_zero]
  exact Units.ext (smul_left_injective K h (hp.symm.trans (one_smul K _).symm))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem project_field (sep : G.separating) (d : F.Data) (i : F.P) (a : A)
    (hv : v ∈ subgroupLie F.T.τ.range) :
    d.rightSplit.proj i (Cartier.field G v a) = F.T.dChar i v • d.rightSplit.proj i a := by
  rw [← d.rightSplit.sum_proj a,map_sum,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Cartier.Eigen.tangent sep (d.right_eig j a) hv,map_smul]
  by_cases he : i = j
  · rw [he]
  rw [d.rightSplit.proj_other he (d.rightSplit.weight_proj _ _),smul_zero,smul_zero]

def Flat (red : G.Reductive) (x : Null G) (a : A) : Prop :=
  ∀ {P v}, Motion red x P v → Cartier.field G v a = 0

theorem even (red : G.Reductive) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) (hf : Flat red x a)
    (h : d.rightSplit.proj i a ≠ 0) (j : F.P) (hj : j ∈ d.roots) (hw : w j = -j) :
    Even (Lattice.pair i (d.coroot j)) := by
  let := red.domain
  obtain ⟨r,hd⟩ := root_structure K G red F d
  have hi : (expPoint red x).val * (expPoint red x).val = 1 := by
    rw [← sq]
    exact (expPoint red x).property
  obtain ⟨q,hq⟩ := compatible_negated r hd hn hi hj hw ((r.rootGroups hd).root j hj)
  have he := project_field (G.separating_of_smooth red.smooth) d i a q.coroot_mem
  rw [hf (coroot_motion red x r hd hn hj hw q hq),map_zero,q.coroot_pair] at he
  have ht := (smul_eq_zero.mp he.symm).resolve_right h
  rw [CharP.intCast_eq_zero_iff K 2] at ht
  simpa only [even_iff_two_dvd,Nat.cast_ofNat] using ht

theorem flat_toral (hs : Semisimple G) (hc : SimplyConnected G) (red : G.Reductive)
    (x : Null G) (d : F.Data) (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (hf : Flat red x a) (ha : RightFixed (expPoint red x).val a)
    (v : toralFixed F (expPoint red x).val) : Cartier.field G v.val a = 0 := by
  have hi := (expPoint red x).property
  have hw := action_involutive hn (inv_eq_of_mul_eq_one_right (by rwa [← sq]))
  obtain ⟨P,N,hP,hN,he,b,μ,hd,hm,ho⟩ := adapt red d hw
  let J := chamber F hP hN he
  have hn' : J.Implements (expPoint red x).val w.toLinearMap := hn
  apply b.right_ext
  intro i
  rw [project_field (G.separating_of_smooth red.smooth) b i a v.property.1,map_zero]
  by_cases h : b.rightSplit.proj i a = 0
  · rw [h,smul_zero]
  have hi' := anti hn' hi ha h
  have hl := even_lift hs hc hd hm ho hn' hw i hi' (even red x hn' hf h)
  rw [(ManuscriptOrdinary.toral_test red b hn' hi i hi').mpr hl v,zero_smul]

theorem flat_mem (hs : Semisimple G) (hc : SimplyConnected G) (red : G.Reductive)
    (x : Null G) (d : F.Data) (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (ho : OpenAt F (expPoint red x).val) (hf : Flat red x a) (ha : RegularSquare red x a) :
    a ∈ orbit_normal red x :=
  stationary_of_toral red d x hn (open_omega_empty red d (expPoint red x).property hn ho)
    (fixed ha) (flat_toral hs hc red x d hn hf (fixed ha))

end PhaseTwo.ManuscriptPicard
