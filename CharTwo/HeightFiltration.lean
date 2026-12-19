import CharTwo.Chain
import CharTwo.HeightUpper
import CharTwo.TheoremB

/-!
# A good filtration from filled height quotients

At a fixed height use the inverse images of partial sums of the row.
Splicing these finite chains gives a countable exhaustive filtration
even if infinitely many heights do not occur.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} [Infinite K]
  (d : F.Data) (X : G.AlgebraAction B)

/-- One step together with the actual quotient map for a strict step. -/
def GoodStep (S T : Submodule K B) : Prop :=
  S ≤ T ∧ ∃ ht : ∀ g : G.Point K, ∀ x ∈ T, X.act g x ∈ T,
    S = T ∨ ∃ a : F.P, d.Dominant a ∧ ∃ f : T →ₗ[K] d.nabla a, Function.Surjective f ∧
      (∀ x : T, f x = 0 ↔ x.val ∈ S) ∧
        ∀ (g : G.Point K) (x : T), f ⟨X.act g x.val,ht g _ x.property⟩ = inducedAct d.weights a g (f x)

namespace Peaks
variable {d X} {e : B →ₐ[K] K} (p : d.Peaks X e)

/-- Only sections indexed by S may occur in the row at m. -/
def part (m : ℤ) (S : Finset ↥(p.expansion.row m)) : Submodule K B where
  carrier := {x | x ∈ d.W X.rep m ∧ ∀ i : p.expansion.row m, i ∉ S → d.matrix X e i.val.val x = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => map_zero _⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1,fun i hi => by
    rw [map_add, hx.2 i hi, hy.2 i hi, add_zero]⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem _ c hx.1,fun i hi => by rw [map_smul, hx.2 i hi, smul_zero]⟩

theorem part_stable (m : ℤ) (S : Finset ↥(p.expansion.row m)) (g : G.Point K)
    (x : B) (hx : x ∈ p.part m S) : X.act g x ∈ p.part m S := by
  refine ⟨d.W_act X hx.1 g,fun i hi => funext fun y => ?_⟩
  rw [d.matrix_act, hx.2 i hi]
  rfl

theorem part_empty (m : ℤ) : p.part m ∅ = d.W X.rep (m-1) := by
  ext x
  constructor
  · exact fun h => (p.kernel h.1).mp fun i hi => h.2 ⟨i,p.expansion.mem_row.mpr hi⟩
      (Finset.notMem_empty _)
  · exact fun h => ⟨d.W_mono X.rep (by omega : m-1 ≤ m) h,fun i _ =>
      d.matrix_prev X e h (p.expansion.mem_row.mp i.property)⟩

theorem part_univ (m : ℤ) : p.part m Finset.univ = d.W X.rep m := by
  ext x
  exact ⟨fun h => h.1,fun h => ⟨h,fun i hi => (hi (Finset.mem_univ i)).elim⟩⟩

def entry (m : ℤ) (S : Finset ↥(p.expansion.row m)) (i : p.expansion.row m) :
    p.part m S →ₗ[K] d.nabla i.val.val :=
  ((d.matrix X e i.val.val).domRestrict _).codRestrict _ fun x =>
    p.matrix_mem x.property.1 (p.expansion.mem_row.mp i.property)

theorem entry_val (m : ℤ) (S : Finset ↥(p.expansion.row m)) (i : p.expansion.row m)
    (x : p.part m S) : (p.entry m S i x).val = d.matrix X e i.val.val x.val := rfl

theorem entry_surjective (full : p.Full) (m : ℤ) (S : Finset ↥(p.expansion.row m))
    (i : p.expansion.row m) (hi : i ∈ S) : Function.Surjective (p.entry m S i) := by
  intro y
  obtain ⟨x,hx⟩ := full m (Pi.single i y)
  have hm : x.val ∈ p.part m S := by
    refine ⟨x.property,fun j hj => ?_⟩
    have he := congrFun hx j
    rw [Pi.single_eq_of_ne (show j ≠ i from fun h => hj (h ▸ hi))] at he
    exact congrArg Subtype.val he
  refine ⟨⟨x.val,hm⟩,?_⟩
  have he := congrFun hx i
  rw [Pi.single_eq_same] at he
  exact he

theorem step (full : p.Full) (m : ℤ) (S : Finset ↥(p.expansion.row m))
    (i : p.expansion.row m) (hi : i ∉ S) :
    d.GoodStep X (p.part m S) (p.part m (insert i S)) := by
  refine ⟨fun x hx => ⟨hx.1,fun j hj => hx.2 _ (fun h => hj (Finset.mem_insert_of_mem h))⟩,
    p.part_stable _ _,Or.inr ⟨i.val.val,i.val.property.2,p.entry _ _ i,
      p.entry_surjective full m _ i (Finset.mem_insert_self _ _),fun x => ?_,fun g x => ?_⟩⟩
  · constructor
    · intro hz
      refine ⟨x.property.1,fun j hj => ?_⟩
      by_cases he : j = i
      · subst j
        exact congrArg Subtype.val hz
      · exact x.property.2 j (by simp [he,hj])
    · exact fun h => Subtype.ext (h.2 i hi)
  · exact Subtype.ext (funext fun y => d.matrix_act X e _ _ _ y)

theorem chain (full : p.Full) (m : ℤ) :
    Chain (d.GoodStep X) (d.W X.rep (m-1)) (d.W X.rep m) := by
  suffices h : ∀ S, Chain (d.GoodStep X) (p.part m ∅) (p.part m S) by
    simpa only [part_empty,part_univ] using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact Chain.refl _
  | insert i S hi ih => exact ih.snoc (p.step full m S i hi)

theorem good (full : p.Full) : Nonempty (d.GoodFiltration X) := by
  let L (n : ℕ) := d.W X.rep ((n : ℤ)-1)
  have hl (n : ℕ) : Chain (d.GoodStep X) (L n) (L (n+1)) := by
    dsimp only [L]
    rw [show (((n+1 : ℕ) : ℤ)-1) = n by omega]
    exact p.chain full n
  obtain ⟨f,h₀,hf,hr⟩ := Chain.join L hl (fun _ => ⟨le_rfl,
    fun g _ hx => d.W_act X hx g,Or.inl rfl⟩)
  have bot : f 0 = ⊥ := h₀.trans (p.W_neg (m := ((0 : ℕ) : ℤ)-1) (by omega))
  have hstable : ∀ n (g : G.Point K), ∀ x ∈ f n, X.act g x ∈ f n := by
    intro n
    cases n with
    | zero =>
      rw [bot]
      exact fun _ _ hx => by rw [(Submodule.mem_bot K).mp hx, map_zero]; exact Submodule.zero_mem _
    | succ n => exact (hf n).2.choose
  refine ⟨⟨f,bot,monotone_nat_of_le_succ (fun n => (hf n).1),fun x => ?_, hstable,fun n => ?_⟩⟩
  · obtain ⟨m,hm⟩ := d.W_exhaustive X.rep x
    obtain ⟨j,hj⟩ := hr (m.toNat+1)
    exact ⟨j,hj ▸ (show x ∈ L (m.toNat+1) from d.W_mono X.rep (by omega) hm)⟩
  · exact (hf n).2.choose_spec

theorem conclusion (sec : d.HasSections) (full : p.Full) : d.WeightConclusion X :=
  ⟨⟨p.upperIso full sec⟩,⟨p.heightIso full⟩,p.good full⟩

theorem conclusion_of_lower (fin : d.FiniteSections) (sec : d.HasSections) (lo : p.LowerBound) :
    d.WeightConclusion X := p.conclusion sec (p.full_of_lower fin lo)

end Peaks
end
end CharTwo.AffineGroup.Flag.Data
