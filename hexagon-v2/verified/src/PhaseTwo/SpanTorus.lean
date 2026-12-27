import PhaseTwo.SpanInvolution

/-! # The central obstruction on the full involution locus -/

namespace PhaseTwo.Span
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
open CharTwo.PhaseTwo.AC


theorem EvenWeight.undominated (h : EvenWeight d lam) (red : G.Reductive)
    {v : G.lie} (hv : v ∈ involutionTangent G) (ht : v ∈ subgroupLie F.T.τ.range) :
    F.T.dChar lam v = 0 := by
  let n := ∑ a ∈ d.roots, (Lattice.pair lam (d.coroot a)).natAbs
  let y := n • d.rootSum
  have hd : d.Dominant (lam + (y+y)) := by
    intro a ha
    have hi : (Lattice.pair lam (d.coroot a)).natAbs ≤ n :=
      Finset.single_le_sum (f := fun b => (Lattice.pair lam (d.coroot b)).natAbs)
        (fun _ _ => Nat.zero_le _) ha
    have hp : 0 < Lattice.pair d.rootSum (d.coroot a) := by
      rw [Data.rootSum,sum_pair]
      exact (d.parity red).signed.strictly_dominant ha
    have hl : (n : ℤ) ≤ (n : ℤ) * Lattice.pair d.rootSum (d.coroot a) :=
      le_mul_of_one_le_right (by omega) (by omega)
    unfold y
    rw [add_pair,add_pair,← natCast_zsmul,smul_pair]
    omega
  have he : EvenWeight d (lam+(y+y)) := by
    intro i
    rw [add_pair,add_pair]
    exact (h i).add ⟨_,rfl⟩
  have hh := he.torus red hd hv ht
  rwa [F.T.dChar_add ht,F.T.dChar_add ht,CharTwo.add_self_eq_zero,add_zero] at hh

def profile (d : F.Data) : F.P →+ (Node d → ZMod 2) where
  toFun x i := (Lattice.pair x (d.coroot i.val) : ZMod 2)
  map_zero' := by ext; simp [zero_pair]
  map_add' x y := by ext; simp [add_pair]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem even_iff : EvenWeight d lam ↔ profile d lam = 0 := by
  unfold EvenWeight
  rw [funext_iff]
  exact forall_congr' fun i => by
    change Even _ ↔ (Lattice.pair lam (d.coroot i.val) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,even_iff_two_dvd, Nat.cast_ofNat]

theorem binary_factor {M N V : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
    [Module (ZMod 2) V] (u : M →+ V) (χ : M →+ N) (h : ∀ x, u x = 0 → χ x = 0) :
    ∃ ℓ : V →+ N, ∀ x, ℓ (u x) = χ x := by
  let W := AddSubgroup.toZModSubmodule 2 u.range
  obtain ⟨D,hD⟩ := W.exists_isCompl
  let P := W.projection D hD
  have hp (x : V) : ∃ y, u y = P x := Submodule.projection_apply_mem hD x
  choose g hg using hp
  have he (a b : M) (hab : u a = u b) : χ a = χ b := by
    rw [← sub_eq_zero,← map_sub]
    exact h _ (by rw [map_sub,hab,sub_self])
  let L : V →+ N :=
    { toFun := fun x => χ (g x)
      map_zero' := h _ (by rw [hg,map_zero])
      map_add' := fun x y => by
        rw [← map_add]
        exact he _ _ (by rw [hg,map_add,map_add,hg,hg]) }
  exact ⟨L,fun x => he _ x ((hg _).trans (Submodule.projection_apply_of_mem_left hD
    (show u x ∈ W from ⟨x,rfl⟩)))⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem toral_expansion (χ : F.P →+ K) (h : ∀ x, EvenWeight d x → χ x = 0) :
    ∃ c : Node d → K, ∀ x, χ x = ∑ i, c i * (Lattice.pair x (d.coroot i.val) : K) := by
  obtain ⟨ℓ,hℓ⟩ := binary_factor (profile d) χ (fun x hx => h x (even_iff.mpr hx))
  let e : Node d → Node d → ZMod 2 := fun i => Pi.single i 1
  refine ⟨fun i => ℓ (e i),fun x => ?_⟩
  have he : profile d x = ∑ i, Lattice.pair x (d.coroot i.val) • e i := by
    funext j
    simp [e,profile,Finset.sum_apply,Pi.single_apply,zsmul_eq_mul]
  rw [← hℓ,he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,zsmul_eq_mul,mul_comm]

theorem torus_span (red : G.Reductive) (p : d.RootGroups) {v : G.lie}
    (hv : v ∈ involutionTangent G) (ht : v ∈ subgroupLie F.T.τ.range) :
    ∃ c : Node d → K, v = ∑ i, c i • (rootAt p i).corootTangent := by
  let χ : F.P →+ K :=
    { toFun := fun a => F.T.dChar a v
      map_zero' := F.T.dChar_zero ht
      map_add' := F.T.dChar_add ht }
  obtain ⟨c,hc⟩ := toral_expansion χ (fun _ hx => hx.undominated red hv ht)
  refine ⟨c,sub_eq_zero.mp ?_⟩
  apply F.T.dChar_detect
  · exact Submodule.sub_mem _ ht (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (rootAt p i).coroot_mem)
  intro x
  rw [map_sub,map_sum,sub_eq_zero]
  exact (hc x).trans (Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,Root.coroot_pair])

end
end PhaseTwo.Span
