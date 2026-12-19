import CharTwo.CartanDirections
import CharTwo.LocalHighest
import CharTwo.CascadeRank
import CharTwo.VertexFChamber

/-!
# The degree of the sum of the positive roots

At each highest-root step the first slab is paired by b ↦ a−b.
It contributes its cardinality to the current coroot and zero to the
remaining perpendicular coroots. Hence the sum of the positive roots
has cascade degree N+r for every central form. It is cofinal in the
monoid of self-dual dominant weights.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open CharTwo.Lattice
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {S C : Finset F.P} {a b c : F.P}

namespace Grade
variable (g : d.Grade S a)
include g

theorem slab_involves (hb : b ∈ S) (hp : Lattice.pair b (d.coroot a) = 1) :
    a-b ∈ S ∧ Lattice.pair (a-b) (d.coroot a) = 1 := by
  have h := g.sys.signed _ g.high.1 _ hb
  rw [reflection_apply,hp,one_smul,neg_sub] at h
  refine ⟨h.resolve_left (fun hn => ?_),?_⟩
  · have hh := g.nonneg hn
    rw [sub_pair,hp,g.two] at hh
    omega
  rw [sub_pair,g.two,hp]
  decide

theorem slab_cancel (hc : Lattice.pair a (d.coroot c) = 0) :
    ∑ b ∈ S.filter (fun b => Lattice.pair b (d.coroot a) = 1),
      Lattice.pair b (d.coroot c) = 0 := by
  let T := S.filter (fun b => Lattice.pair b (d.coroot a) = 1)
  have ht {b : F.P} (hb : b ∈ T) : a-b ∈ T :=
    Finset.mem_filter.mpr (g.slab_involves (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2)
  have he : ∑ b ∈ T, Lattice.pair b (d.coroot c) =
      ∑ b ∈ T, -Lattice.pair b (d.coroot c) := by
    apply Finset.sum_bij (fun b _ => a-b)
    · exact fun _ hb => ht hb
    · exact fun _ _ _ _ hh => sub_right_inj.mp hh
    · exact fun b hb => ⟨a-b,ht hb,sub_sub_cancel _ _⟩
    intro b _
    rw [sub_pair,hc,zero_sub,neg_neg]
  rw [Finset.sum_neg_distrib] at he
  change ∑ b ∈ T, Lattice.pair b (d.coroot c) = 0
  omega

variable [Infinite K]

theorem perpendicular_summation (hc : c ∈ d.perp S a) :
    ∑ b ∈ S, Lattice.pair b (d.coroot c) =
    ∑ b ∈ d.perp S a, Lattice.pair b (d.coroot c) := by
  obtain ⟨hc,hp⟩ := Finset.mem_filter.mp hc
  have ha := (d.pair_zero_iff (g.sys.sub hc) g.root).mp hp
  let f := fun b => Lattice.pair b (d.coroot c)
  let p := fun b => Lattice.pair b (d.coroot a)
  calc
    _ = (∑ b ∈ S, if p b = 1 then f b else 0) +
        ∑ b ∈ S, if p b = 0 then f b else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases h : b = a
      · subst b
        simp only [f,ha,ite_self,add_zero]
      have hl := g.nonneg hb
      have hu := g.one hb h
      rcases show p b = 0 ∨ p b = 1 from (by unfold p;omega) with he|he <;> simp [he,f]
    _ = _ := by
      rw [← Finset.sum_filter,← Finset.sum_filter,g.slab_cancel ha,zero_add]
      rfl

theorem current_sum :
    ∑ b ∈ S, Lattice.pair b (d.coroot a) = (S.card:ℤ) - (d.perp S a).card + 1 := by
  calc
    _ = ∑ b ∈ S, ((1:ℤ) - (if Lattice.pair b (d.coroot a) = 0 then 1 else 0)
          + (if b = a then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro b hb
      by_cases h : b = a
      · subst b;simp [g.two]
      have hl := g.nonneg hb
      have hu := g.one hb h
      rw [ite_eq_right h]
      split <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_filter,
        Finset.sum_ite_eq',ite_eq_left g.high.1,Finset.sum_const,Finset.sum_const,
        nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
      rfl

end Grade

variable [Infinite K]

theorem cascade_total (r : Cascade d.coroot S C) (hs : d.Subsystem S) :
    ∑ c ∈ C, ∑ b ∈ S, Lattice.pair b (d.coroot c) = (S.card:ℤ) + C.card := by
  induction r with
  | empty => simp
  | @step S C a high rest ih =>
    have g : d.Grade S a := ⟨hs,high⟩
    have h0 : a ∉ C := fun h => by
      have he := (Finset.mem_filter.mp (rest.subset h)).2
      rw [g.two] at he
      contradiction
    have he : ∑ c ∈ C, ∑ b ∈ S, Lattice.pair b (d.coroot c) =
        ((d.perp S a).card:ℤ) + C.card := by
      refine Eq.trans ?_ (ih (hs.perp a))
      exact Finset.sum_congr rfl fun c hc => g.perpendicular_summation (rest.subset hc)
    rw [Finset.sum_insert h0,g.current_sum,he,Finset.card_insert_of_notMem h0]
    omega

theorem regularWeight_degree (h : d.RootSupport) (o : d.Opposes) (e : d.Expansion)
    (hw : d.InvolutiveLongest) : d.degree (regularWeight h.signed o).val = d.D := by
  rw [degree_sum]
  change ∑ c ∈ d.cascade, Lattice.pair (∑ b ∈ d.roots, b) (d.coroot c) = _
  simp only [sum_pair,cascade_total d.recursion h.subsystem,e.rank hw,D,N,Nat.cast_add]

theorem regularWeight_chamber (h : d.Signed) (o : d.Opposes) :
    Vertex.FRegular.Chamber (regularWeight h o) := by
  constructor
  · intro i j hij
    have he : ∃ k, i.val k ≠ j.val k := by
      by_contra! hn
      exact hij (Subtype.ext (funext hn))
    obtain ⟨k,hk⟩ := he
    exact ⟨⟨⟨fun x => x.val k,rfl⟩,fun _ _ => rfl⟩,hk⟩
  intro i
  let δ := regularWeight h o
  let n := d.roots.sup (fun b => (Lattice.pair i.val (d.coroot b)).toNat)
  have hm : n • δ.val - i.val ∈ d.Λ := by
    refine ⟨d.Γ.sub_mem (d.Γ.nsmul_mem δ.property.1 n) i.property.1,fun b hb => ?_⟩
    rw [sub_pair,← natCast_zsmul,smul_pair]
    have hp : 1 ≤ Lattice.pair δ.val (d.coroot b) := regularWeight_pos h o ⟨b,hb⟩
    have hl : (Lattice.pair i.val (d.coroot b)).toNat ≤ n :=
      Finset.le_sup (f := fun b => (Lattice.pair i.val (d.coroot b)).toNat) hb
    have he := mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg n)
    omega
  exact ⟨n,⟨_,hm⟩,Subtype.ext (add_sub_cancel _ _)⟩

end CharTwo.AffineGroup.Flag.Data
