import CharTwo.CascadeLattice
import CharTwo.SymbolCentralFrame

/-!
# Integral cascade calculations

The highest-perpendicular recursion gives a triangular pairing matrix.
The expansion of the involution forces the other half of this matrix
to vanish as well. No division by two occurs in the character lattice.
-/
namespace CharTwo
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

namespace Lattice
variable {r : ℕ} {S C : Finset (Lattice r)} {y : Lattice r → Lattice r}

theorem sum_pair {ι : Type} (s : Finset ι) (f : ι → Lattice r) (b : Lattice r) :
    Lattice.pair (∑ i ∈ s, f i) b = ∑ i ∈ s, Lattice.pair (f i) b := by
  simp only [Lattice.pair, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem Cascade.independent (c : Cascade y S C) (h : ∀ b ∈ S, Lattice.pair b (y b) = 2)
    {f : Lattice r → ℤ} (hz : ∑ b ∈ C, f b • b = 0) : ∀ b ∈ C, f b = 0 := by
  induction c with
  | empty => simp
  | @step S C a high rest ih =>
    have ha := h a high.1
    have hp (b : Lattice r) (hb : b ∈ C) := (Finset.mem_filter.mp (rest.subset hb)).2
    have hn : a ∉ C := fun h' => by have := hp a h'; omega
    rw [Finset.sum_insert hn] at hz
    have he := congrArg (fun x => Lattice.pair x (y a)) hz
    rw [add_pair,smul_pair,ha,sum_pair,zero_pair,Finset.sum_eq_zero (fun b hb => by
      rw [smul_pair,hp b hb,mul_zero])] at he
    have hf : f a = 0 := by omega
    rw [hf,zero_smul,zero_add] at hz
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hm
    · exact hf
    · exact ih (fun x hx => h x (Finset.mem_filter.mp hx).1) hz b hm

end Lattice

namespace AffineGroup.Flag.Data
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def InvolutiveLongest (d : F.Data) : Prop := ∀ a, d.w₀ (d.w₀ a) = a

theorem InvolutiveLongest.image (hw : d.InvolutiveLongest) (a : F.P) :
    a-d.w₀ a ∈ d.Γ := by
  rw [d.mem_Γ,map_sub,hw,neg_sub]

private theorem roots_gamma (hw : d.InvolutiveLongest) {S C : Finset F.P}
    (hc : Cascade d.coroot S C) (hs : S ⊆ d.roots)
    (e : ∀ a ∈ C, a-d.w₀ a = ∑ b ∈ C, Lattice.pair a (d.coroot b) • b) :
    ∀ a ∈ C, a ∈ d.Γ := by
  induction hc with
  | empty => simp
  | @step S C a high rest ih =>
    have ha := (d.reflection a (hs high.1)).1
    have hp (b : F.P) (hb : b ∈ C) := (Finset.mem_filter.mp (rest.subset hb)).2
    have hn : a ∉ C := fun h' => by have := hp a h'; omega
    have hm := ih ((Finset.filter_subset _ _).trans hs) (fun b hb => by
      rw [e b (Finset.mem_insert_of_mem hb),Finset.sum_insert hn,hp b hb,zero_smul,zero_add])
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | h
    · have he := hw.image b
      rw [e b (Finset.mem_insert_self _ _),Finset.sum_insert hn,ha] at he
      have h2 := (d.Γ.add_mem_iff_left (d.Γ.sum_mem fun x hx => d.Γ.smul_mem _ (hm x hx))).mp he
      rw [d.mem_Γ,map_smul,← smul_neg] at h2
      rw [d.mem_Γ]
      funext i
      have hi := congrFun h2 i
      simp only [Pi.smul_apply,smul_eq_mul] at hi
      omega
    · exact hm b h

namespace Expansion
variable (e : d.Expansion) (hw : d.InvolutiveLongest)
include e hw

theorem root_gamma (a : F.P) (ha : a ∈ d.cascade) : a ∈ d.Γ :=
  roots_gamma hw d.recursion (Finset.Subset.refl _) (fun b _ => e b) a ha

theorem orthogonal {a b : F.P} (ha : a ∈ d.cascade) (hb : b ∈ d.cascade) (hne : a ≠ b) :
    Lattice.pair a (d.coroot b) = 0 := by
  let f (x : F.P) := Lattice.pair a (d.coroot x) - if a = x then (2 : ℤ) else 0
  have hz : ∑ x ∈ d.cascade, f x • x = 0 := by
    simp only [f,sub_smul,ite_smul,zero_smul,Finset.sum_sub_distrib,Finset.sum_ite_eq,ha,
      ite_true,← e.twice (e.root_gamma hw a ha)]
    rw [show (2 : ℤ) = 1+1 from rfl, add_smul,one_smul,sub_self]
  have hf := d.recursion.independent (fun x hx => (d.reflection x hx).1) hz b hb
  simpa only [f,ite_eq_right hne,sub_zero] using hf

theorem degree_root (a : F.P) (ha : a ∈ d.cascade) : d.degree a = 2 := by
  rw [d.degree_sum,Finset.sum_eq_single a]
  · exact (d.reflection a (d.recursion.subset ha)).1
  · exact fun _ hb hne => e.orthogonal hw ha hb hne.symm
  · exact fun h => (h ha).elim

end Expansion
end AffineGroup.Flag.Data
end
end CharTwo
