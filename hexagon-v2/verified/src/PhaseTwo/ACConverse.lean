import PhaseTwo.ACPivot

/-!
# Cascade independence from the Cartan and central-lattice conditions

The odd pivot gives a linear functional over the prime field separating
the first cascade coroot from the span of all following coroots.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


def reducePair (x : F.P) : (Fin F.rank → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun y := ∑ i, (x i : ZMod 2) * y i
  map_add' y z := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

section
omit [CharP K 2] [Algebra.FiniteType K A]

omit [IsAlgClosed K] in
theorem reducePair_apply (x : F.P) (y : F.Y) :
    reducePair (F := F) x (OrbitLattice.reduce y) = (Lattice.pair x y : ZMod 2) := by
  change ∑ i, (x i : ZMod 2) * (y i : ZMod 2) = _
  rw [Lattice.pair,Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => (Int.cast_mul _ _).symm

theorem cascade_independent (hs : d.RootSupport) (hd : d.NoDouble)
    (h : RowBound d) (μ : OddWeights d) {S C : Finset F.P}
    (hc : Lattice.Cascade d.coroot S C) (s : Supported d S) :
    LinearIndepOn (ZMod 2) (fun b : F.P => OrbitLattice.reduce (d.coroot b)) (C : Set F.P) := by
  induction hc with
  | empty =>
    rw [Finset.coe_empty]
    exact linearIndepOn_empty _ _
  | @step S C a ha hc ih =>
    obtain ⟨x,hx,hz⟩ := odd_pivot s hs hd h μ ha
    rw [Finset.coe_insert]
    apply (ih (s.perp hs hd ha)).insert
    let f := reducePair (F := F) x
    have he : Submodule.span (ZMod 2)
        ((fun b => OrbitLattice.reduce (d.coroot b)) '' (C : Set F.P)) ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,hb,rfl⟩
      change OrbitLattice.reduce (d.coroot b) ∈ f.ker
      rw [LinearMap.mem_ker]
      change reducePair (F := F) x (OrbitLattice.reduce (d.coroot b)) = 0
      rw [reducePair_apply,hz b (hc.subset hb),Int.cast_zero]
    intro hm
    have hh := LinearMap.mem_ker.mp (he hm)
    change reducePair (F := F) x (OrbitLattice.reduce (d.coroot a)) = 0 at hh
    rw [reducePair_apply,ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
    rw [Int.odd_iff] at hx
    omega

theorem independent_iff_rowBound_saturated (hs : d.RootSupport) (hd : d.NoDouble)
    (hex : d.Expansion) (w : d.Representative) :
    LinearIndependent (ZMod 2) (fun b : d.cascade => OrbitLattice.reduce (d.coroot b.val)) ↔
      RowBound d ∧ SimpleSaturated d := by
  constructor
  · intro hi
    have ha := (cascadeCorootsMod2Indep_iff_antiFixedCocharEqCascadeSpan hex w.involutive).mp hi
    exact ⟨rowBound hs hd hex w ha,saturated hs hd hex w ha⟩
  · rintro ⟨h,h'⟩
    obtain ⟨μ⟩ := oddWeights_iff_saturated.mpr h'
    exact cascade_independent hs hd h μ d.recursion (supported_full hs)

end

theorem independent_iff_cartan (red : G.Reductive) :
    CascadeCorootsMod2Indep red ↔ ∀ (F : G.Flag) (d : F.Data), RowBound d ∧ SimpleSaturated d := by
  let := red.domain
  unfold CascadeCorootsMod2Indep
  apply forall_congr'
  intro F
  apply forall_congr'
  intro d
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hs := rank.spaces hd
  exact independent_iff_rowBound_saturated hs.support hd
    (hs.lattice rank.central) (hs.longestRepresentative rank.central)

end
end CharTwo.PhaseTwo.AC
