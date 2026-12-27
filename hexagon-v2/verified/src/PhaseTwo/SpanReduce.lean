import PhaseTwo.SpanFlatRoot

/-! # All nonconstant weights agree, leaving a torus character test -/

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

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {red : G.Reductive} (P : Packet red d x)

include P in
theorem Packet.active_pos (ha : a ∈ d.roots) (h : Active F (groupTangent (expPoint red x).val) a) :
    Active F (orbitSpan x.val) a := by
  obtain ⟨s,π,c⟩ := exists_cut red d (orbit_stable x.val)
  let H := (subtorus F.T c.surj).central ⊤
  have hs : Supported d (orbitSpan x.val) a := by
    apply c.supported a ha
    obtain ⟨v,hv,hn,hw⟩ := h
    obtain ⟨u,_,hu⟩ := c.lift red hv
    have ht := (Hull.torus_weight H F.T (torus_subcentral F.T c.surj)).mpr
      (show F.T.Weight a ((Hull.incl H).tangent u) by rw [hu]; exact hw)
    have hne : u ≠ 0 := fun hz => hn (by rw [← hu,hz,map_zero])
    exact ((subcentral_weights red d c.surj a).mp ⟨((d.positive _).mp ha).1,u,hne,ht⟩).2
  by_contra hm
  let B : Block d (orbitSpan x.val) := ⟨red,orbit_stable _,a,ha,hm,hs⟩
  by_cases he : B.flat
  · exact P.flat B he h
  exact P.nonflat B he h

include P in
theorem Packet.active_signed (ha : a ∈ d.signedRoots)
    (h : Active F (groupTangent (expPoint red x).val) a) : Active F (orbitSpan x.val) a := by
  rcases (d.mem_signedRoots _).mp ha with hp|hn
  · exact P.active_pos hp h
  have h' := P.active_pos hn ((Active.neg_iff (orbit_group_stable _) hn).mp
    (by rw [neg_neg]; exact h))
  simpa only [neg_neg] using (Active.neg_iff (orbit_stable x.val) hn).mpr h'

structure AtVertex (red : G.Reductive) (x : Null G) (v : G.lie) (F : G.Flag) : Prop where
  tangent : v ∈ groupTangent (expPoint red x).val
  toral : v ∈ subgroupLie F.T.τ.range

variable {v : G.lie}

include P in
theorem AtVertex.long (hv : AtVertex red x v F) {B : Block d (orbitSpan x.val)} (ha : B.long a) :
    F.T.dChar a v = 0 := by
  have hm : ¬ Active F (groupTangent (expPoint red x).val) a :=
    fun h => ha.2 (P.active_signed (B.signed ha.1) h)
  rcases (d.mem_signedRoots _).mp (B.signed ha.1) with hp|hn
  · exact (orbit_group_stable _).missing red hp hm hv.tangent hv.toral
  have h := (orbit_group_stable _).missing red hn
    (fun h => hm (by simpa only [neg_neg] using (Active.neg_iff (orbit_group_stable _) hn).mpr h))
    hv.tangent hv.toral
  rwa [F.T.dChar_neg hv.toral,neg_eq_zero] at h

include P in
theorem AtVertex.short (hv : AtVertex red x v F) {B : Block d (orbitSpan x.val)}
    (hn : ¬ B.flat) (hs : B.sparse) (ha : B.short a) : F.T.dChar a v = 0 := by
  obtain ⟨D,_,S,h⟩ := P.sparse B hn hs
  obtain ⟨i,hi,hne⟩ := D.input ha
  obtain ⟨j,hj⟩ := D.output ha
  have he := h v hv.tangent i j (S.products hs i j)
  rw [matrix_toral hi _ hv.toral,F.T.tangent_ad hv.toral hi,map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_right (hj.ne hi hne)

def Compatible (d : F.Data) (W : Submodule K G.lie) (lam : F.P) : Prop :=
  ∀ a ∈ d.roots, Active F W a → Even (Lattice.pair lam (d.coroot a))

theorem AtVertex.mem (hv : AtVertex red x v F)
    (h : ∀ lam, Compatible d (orbitSpan x.val) lam → F.T.dChar lam v = 0) :
    v ∈ orbitSpan x.val := by
  classical
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  let S := d.roots.filter (Active F (orbitSpan x.val))
  let u : F.P →+ (S → ZMod 2) :=
    { toFun := fun a i => (Lattice.pair a (d.coroot i.val) : ZMod 2)
      map_zero' := by ext; simp [zero_pair]
      map_add' := by intros; ext; simp [add_pair] }
  let χ := F.T.differentialAt v hv.toral
  have he (a) (ha : u a = 0) : χ a = 0 := by
    apply h
    intro b hb hm
    have hh := congrFun ha (⟨b,Finset.mem_filter.mpr ⟨hb,hm⟩⟩ : S)
    change (Lattice.pair a (d.coroot b) : ZMod 2) = 0 at hh
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat,← even_iff_two_dvd] at hh
  obtain ⟨ℓ,hℓ⟩ := binary_factor u χ he
  let e : S → S → ZMod 2 := fun i => Pi.single i 1
  let r (i : S) := p.root i.val (Finset.mem_filter.mp i.property).1
  have hm (a) : u a = ∑ i : S, Lattice.pair a (d.coroot i.val) • e i := by
    funext j
    simp [e,u,Finset.sum_apply,Pi.single_apply,zsmul_eq_mul]
  have hx : v = ∑ i : S, ℓ (e i) • (r i).corootTangent := by
    apply sub_eq_zero.mp
    apply F.T.dChar_detect ((subgroupLie _).sub_mem hv.toral (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (r i).coroot_mem))
    intro a
    rw [map_sub,map_sum,sub_eq_zero]
    change χ a = _
    rw [← hℓ,hm,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_zsmul,zsmul_eq_mul,map_smul,smul_eq_mul,Root.coroot_pair,mul_comm]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    ((Finset.mem_filter.mp i.property).2.coroot red (orbit_stable x.val)
      (Finset.mem_filter.mp i.property).1 (r i))

include P in
theorem Packet.bound_of_characters
    (h : ∀ v, AtVertex red x v F → ∀ lam, Compatible d (orbitSpan x.val) lam →
      F.T.dChar lam v = 0) : Bound red x := by
  let := red.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  intro v hv
  apply d.weightProj_induction
  intro a
  have hm := d.adSplit.proj_mem (S := groupTangent (expPoint red x).val)
    (fun t _ _ ht => orbit_group_stable _ t ht) hv a
  have hw := d.weightProj_weight a v
  by_cases ha : a = 0
  · subst a
    have he : AtVertex red x (d.weightProj 0 v) F := ⟨hm,rank.central _ hw⟩
    exact he.mem (h _ he)
  by_cases hz : d.weightProj a v = 0
  · rw [hz]; exact Submodule.zero_mem _
  have hr := (d.mem_signedRoots _).mpr (rank.support _ ha _ hz hw)
  exact (P.active_signed hr ⟨_,hm,hz,hw⟩).mem red d ha hw

end
end PhaseTwo.Span
