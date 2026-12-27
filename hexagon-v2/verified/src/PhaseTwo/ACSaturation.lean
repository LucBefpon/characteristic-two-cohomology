import PhaseTwo.ACSimple

/-!
# Odd saturation of the simple coroot lattice

An integral combination of simple coroots divisible by two has a coefficient
vector invariant modulo two under opposition. Reduce the vector to entries
zero and one. Its half is anti-fixed, hence is in the cascade lattice if the
cascade coroots are independent modulo two. Integral independence finishes.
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


def SimpleIndependent (d : F.Data) : Prop :=
  LinearIndependent (ZMod 2) (fun i : Node d => OrbitLattice.reduce (d.coroot i.val))

def SimpleSaturated (d : F.Data) : Prop :=
  ∀ (u : Node d → ℤ) (y : F.Y), coSum d u = (2:ℤ) • y → ∀ i, Even (u i)

def opp (o : d.Opposes) (hw : d.InvolutiveLongest) (i : Node d) : Node d :=
  ⟨-d.w₀ i.val, (simpleRoots_opp_stable o hw).2 _ i.property⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem opp_involutive (o : d.Opposes) (hw : d.InvolutiveLongest) :
    Function.Involutive (opp o hw) := by
  intro i
  apply Subtype.ext
  change -d.w₀ (-d.w₀ i.val) = i.val
  rw [map_neg,hw,neg_neg]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem dual_node (o : d.Opposes) (w : d.Representative) (i : Node d) :
    dualW0 d (d.coroot i.val) = -d.coroot (opp o w.involutive i).val := by
  apply pair_ext (F := F)
  intro z
  rw [pair_dualW0,pair_neg]
  have h := o.pair w (d.w₀ z) i.val (node_root i)
  rw [w.involution,neg_pair] at h
  exact h.symm

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem dual_coSum (o : d.Opposes) (w : d.Representative) (u : Node d → ℤ) :
    dualW0 d (coSum d u) = -coSum d (u ∘ opp o w.involutive) := by
  let p := (opp_involutive o w.involutive).toPerm
  let g : Node d → F.Y := fun i => u (opp o w.involutive i) • d.coroot i.val
  change _ = -∑ i, g i
  rw [← Equiv.sum_comp p g,coSum,map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ = -(u (opp o w.involutive (opp o w.involutive i)) •
    d.coroot (opp o w.involutive i).val)
  rw [opp_involutive o w.involutive i,map_zsmul,dual_node o w,smul_neg]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cascade_coSum (hs : d.RootSupport) (hd : d.NoDouble) {y : F.Y}
    (hy : y ∈ Submodule.span ℤ (d.coroot '' (d.cascade : Set F.P))) :
    ∃ u, coSum d u = y := by
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨_,v,_,hv,_⟩ := root_coords hs hd (d.recursion.subset ha)
    exact ⟨v,hv⟩
  | zero => exact ⟨0,by simp [coSum]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,coSum_add _ _⟩
  | smul n _ _ hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨n • u,coSum_smul _ _⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem sub_dual_cascade (hex : d.Expansion) (y : F.Y) :
    y - dualW0 d y ∈ Submodule.span ℤ (d.coroot '' (d.cascade : Set F.P)) := by
  have h : y - dualW0 d y = ∑ b ∈ d.cascade, Lattice.pair b y • d.coroot b := by
    apply pair_ext (F := F)
    intro x
    rw [pair_sub,pair_dualW0,← sub_pair,hex,sum_pair,pair_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [smul_pair,pair_smul,mul_comm]
  rw [h]
  exact Submodule.sum_mem _ (fun b hb =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,hb,rfl⟩))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem saturated (hs : d.RootSupport) (hd : d.NoDouble) (hex : d.Expansion)
    (w : d.Representative) (ha : AntiFixedCocharEqCascadeSpan d) :
    SimpleSaturated d := by
  let o := hs.opposes hex
  let p := opp o w.involutive
  intro u y hu
  obtain ⟨q,hq⟩ := cascade_coSum hs hd (sub_dual_cascade hex y)
  have hp : u + u ∘ p = (2 : ℤ) • q := by
    apply coSum_injective hs
    rw [coSum_add,coSum_smul,hq,smul_sub,← map_zsmul,← hu,dual_coSum o w,sub_neg_eq_add]
  let v : Node d → ℤ := fun i => u i % 2
  let z : Node d → ℤ := fun i => u i / 2
  have hv : v ∘ p = v := by
    funext i
    have h := congrFun hp i
    change u i + u (p i) = 2 * q i at h
    change u (p i) % 2 = u i % 2
    omega
  have he : u = v + (2:ℤ) • z := by
    funext i
    change u i = u i % 2 + 2 * (u i / 2)
    omega
  have hv' : coSum d v = (2:ℤ) • (y - coSum d z) := by
    rw [smul_sub,← hu]
    rw [he,coSum_add,coSum_smul,add_sub_cancel_right]
  have hanti : dualW0 d (y - coSum d z) = -(y - coSum d z) := by
    have hc : (2:ℤ) • dualW0 d (y-coSum d z) = (2:ℤ) • -(y-coSum d z) := by
      rw [← map_zsmul,smul_neg,← hv',dual_coSum o w,hv]
    funext j
    have hj := congrFun hc j
    simp only [Pi.smul_apply,smul_eq_mul] at hj
    omega
  obtain ⟨r,hr⟩ := cascade_coSum hs hd (ha _ hanti)
  have hh : v = (2:ℤ) • r := by
    apply coSum_injective hs
    rw [coSum_smul,hr,hv']
  intro i
  refine ⟨r i + z i,?_⟩
  have h := congrFun (he.trans (congrArg (fun w => w + (2:ℤ) • z) hh)) i
  change u i = 2 * r i + 2 * z i at h
  omega

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem coSum_reduce (u : Node d → ℤ) :
    OrbitLattice.reduce (coSum d u) =
      ∑ i, (u i : ZMod 2) • OrbitLattice.reduce (d.coroot i.val) := by
  funext j
  simp only [OrbitLattice.reduce,coSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Int.cast_sum,Int.cast_mul]

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem independent_of_saturated (hs : SimpleSaturated d) : SimpleIndependent d := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let u : Node d → ℤ := fun i => (c i).val
  have hu (j : Node d) : (u j : ZMod 2) = c j := by simp [u]
  have h : OrbitLattice.reduce (coSum d u) = 0 := by
    rw [coSum_reduce]
    simpa only [hu] using hc
  have hh (j : Fin F.rank) : (2:ℤ) ∣ coSum d u j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun h j)
  choose y hy using hh
  have h2 : coSum d u = (2:ℤ) • y := funext hy
  obtain ⟨r,hr⟩ := hs u y h2 i
  rw [← hu]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨r,by simpa [two_mul] using hr⟩

end
end CharTwo.PhaseTwo.AC
