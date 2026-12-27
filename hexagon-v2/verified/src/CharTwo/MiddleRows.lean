import CharTwo.MiddleSplit

/-!
# Surjectivity of the ordinary two-sided row maps

The filtered spaces and quotient maps here are exactly the ones used
in the Tate calculation. For each label the lifts of pure tensors have
all *other* components in that row equal to zero.
-/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)
  {a b c : F.P} {x y : A} {u v : G.Point K}


open scoped TensorProduct

theorem label_spec (n : ℕ) (i : q.labels.Index n) :
    d.Dominant (q.labels.wt n i).1 ∧ d.properHeight (q.labels.wt n i).1 = n ∧
      (q.labels.wt n i).2 = -d.w₀ (q.labels.wt n i).1 := by
  have ha := q.expansion.labels_spec q.representative q.opposes q.cell n i
  have hb := d.mem_ordinaryRow.mp ha.1
  exact ⟨hb.1,hb.2,ha.2⟩

variable [CharP K 2] [Algebra.FiniteType K A] [IsDomain A]
  (h : q.parameters.RootSpaces) (hc : F.T.SelfCentralizing) (hr : d.NoDouble)
  (s : G.Smooth)
include h hc hr s

theorem lift_matrix (n : ℕ) (i : F.P × F.P)
    (hi : d.Dominant i.1 ∧ d.properHeight i.1 = n ∧ i.2 = -d.w₀ i.1)
    (l : G.Induced d.boundedWeights i.1) (r : G.Induced d.boundedWeights i.2) :
    ∃ f : (q.cell.stages (n+1)).space,
      q.cell.decomposition.matrix q.cell.test i f.val =
        BigCell.asFunction d.boundedWeights i (l ⊗ₜ[K] r) ∧
      ∀ j : F.P × F.P, d.properHeight j.1 = n → j.2 = -d.w₀ j.1 → j ≠ i →
        q.cell.decomposition.matrix q.cell.test j f.val = 0 := by
  rcases i with ⟨a,b⟩
  change d.Dominant a ∧ d.properHeight a = n ∧ b = -d.w₀ a at hi
  obtain ⟨ha,hn,rfl⟩ := hi
  obtain ⟨x,hx⟩ := l.property.1
  obtain ⟨y,hy⟩ := r.property.1
  change G.regular x = l.val at hx
  change G.regular y = r.val at hy
  have hx' : x ∈ d.inducedSpace a := d.mem_inducedSpace.mpr (hx.symm ▸ l.property)
  have hy' : y ∈ d.inducedSpace (-d.w₀ a) := d.mem_inducedSpace.mpr (hy.symm ▸ r.property)
  obtain ⟨f,hf⟩ := q.lift_all h hc hr s ha hx' hy'
  have hm : f ∈ (q.cell.stages (n+1)).space := by
    change f ∈ q.cell.decomposition.level (heightCut (n+1))
    rw [heightCut_succ,← hn]
    exact hf.level
  refine ⟨⟨f,hm⟩,?_,?_⟩
  · funext z
    have hh := hf.full hx' hy' z.1⁻¹ z.2⁻¹
    rw [middle_matrix,inv_inv,inv_inv,Prod.mk.eta,hx,hy] at hh
    exact hh
  rintro ⟨b,c⟩ hb he hne
  change c = -d.w₀ b at he
  subst c
  have hba : b ≠ a := fun e => hne (by rw [e])
  change d.properHeight b = n at hb
  funext z
  have hh := hf.outside (hn.trans hb.symm).le hba z.1⁻¹ z.2⁻¹
  rw [middle_matrix,inv_inv,inv_inv,Prod.mk.eta] at hh
  exact hh

theorem rows_surjective [∀ i, Module.Finite K (G.Induced d.boundedWeights i)]
    (n : ℕ) : Function.Surjective (q.cell.rows q.labels n) := by
  classical
  let B := q.cell
  let R := q.labels
  let β := fun i : R.Index n => BigCell.Factor (G := G) d.boundedWeights (R.wt n i)
  let L := B.rows R n
  have one (i : R.Index n) (z : β i) : Pi.single (M := β) i z ∈ L.range := by
    induction z using TensorProduct.inductionOn with
    | add w z hw hz =>
      rw [Pi.single_add]
      exact L.range.add_mem hw hz
    | tmul l r =>
      obtain ⟨f,hf,hz⟩ := q.lift_matrix h hc hr s n (R.wt n i) (q.label_spec n i) l r
      refine ⟨f,?_⟩
      funext j
      change B.rows R n f j = _
      rw [B.rows_apply]
      by_cases he : j = i
      · subst j
        rw [Pi.single_eq_same]
        apply BigCell.asFunction_injective
        rw [B.component_apply]
        exact hf
      rw [Pi.single_eq_of_ne he]
      apply (B.component_zero _ (R.height n j) f).mpr
      exact hz (R.wt n j) (q.label_spec n j).2.1 (q.label_spec n j).2.2
        (fun e => he (R.distinct n e))
  intro z
  have he : ∑ i : R.Index n, Pi.single (M := β) i (z i) = z := by
    funext i
    rw [Finset.sum_apply,Fintype.sum_pi_single]
  exact show z ∈ L.range from he ▸ L.range.sum_mem (fun i _ => one i (z i))

end
end CharTwo.AffineGroup.Flag.Data.SectionData
