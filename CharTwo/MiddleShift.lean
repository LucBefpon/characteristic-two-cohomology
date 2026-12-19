import CharTwo.MiddleOne

/-!
# Clearing a homogeneous denominator

The two one-sided lifts each have a single torus label on the cell.
Their product and a complementary minor give a lift after shifting by
a multiple of the sum of positive roots. In this calculation we can
add labels of opposite central signs since there are no lower terms.
-/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)
  {a b c : F.P} {x y : A} {u v : G.Point K}


def Single (a : F.P) (x y : A) : Prop :=
  ∃ f : A, ∀ u ∈ F.U, ∀ v ∈ F.U, ∀ b, q.middle b f u v =
    if b = a then G.regular x u⁻¹ * G.regular y v⁻¹ else 0

theorem single_left (hx : x ∈ d.inducedSpace a) : q.Single a x 1 := by
  refine ⟨G.regularR q.representative.n x,fun u _ v hv b => ?_⟩
  rw [q.middle_section hx u hv,map_one,Pi.one_apply,mul_one]

theorem single_right (hy : y ∈ d.inducedSpace (-d.w₀ a)) : q.Single a 1 y := by
  obtain ⟨f,hf⟩ := q.single_left hy
  refine ⟨G.σ f,fun u hu v hv b => ?_⟩
  rw [middle_inv,hf _ hv _ hu]
  simp only [neg_inj,d.w₀.injective.eq_iff,mul_comm]

theorem single_minor (h : F.Realized a) : q.Single a 1 1 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨f,hf⟩ := q.single_left (hx.induced q.separates)
  refine ⟨f,fun u hu v hv b => ?_⟩
  rw [hf _ hu _ hv,on_upper_minor hx _ (unipotents_inv hu),map_one,Pi.one_apply,Pi.one_apply]

variable {q} {z w : A}

theorem Single.mul (hx : q.Single a x y) (hy : q.Single b z w) : q.Single (a+b) (x*z) (y*w) := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy
  refine ⟨f*g,fun u hu v hv c => ?_⟩
  have hh (i j : F.P) (hn : i ≠ a ∨ j ≠ b) : q.middle i f u v * q.middle j g u v = 0 := by
    rcases hn with hn|hn
    · rw [hf _ hu _ hv,ite_eq_right hn,zero_mul]
    rw [hg _ hu _ hv,ite_eq_right hn,mul_zero]
  split
  · next he =>
    rw [q.middle_mul_of he (fun i j _ => hh i j),hf _ hu _ hv,hg _ hu _ hv,
      ite_eq_left rfl,ite_eq_left rfl,map_mul,map_mul,Pi.mul_apply,Pi.mul_apply,mul_mul_mul_comm]
  next hn =>
    apply q.middle_mul_zero
    intro i j he
    exact hh i j (or_iff_not_imp_left.mpr fun hi hj => hn
      (he.trans (congrArg₂ (·+·) (not_not.mp hi) hj)))

theorem Single.lifts (hx : q.Single a x y) : q.Lifts a x y := by
  obtain ⟨f,hf⟩ := hx
  exact ⟨f,fun u hu v hv => by rw [hf _ hu _ hv,ite_eq_left rfl],
    fun u hu v hv b _ hn => by rw [hf _ hu _ hv,ite_eq_right hn]⟩

variable (q)
include q in
theorem pair_mem (ha : d.Dominant a) : a + -d.w₀ a ∈ d.Λ := by
  refine (d.mem_Λ _).mpr ⟨?_,fun b hb => ?_⟩
  · rw [map_add,map_neg,q.representative.involution,neg_add,neg_neg,add_comm]
  rw [add_pair]
  exact add_nonneg (ha _ hb) (q.opposes.dominant q.representative ha _ hb)

include q in
theorem realizes (i : d.Λ) : F.Realized i.val :=
  q.normalized_minor (q.topSection_mem i) (q.topSection_ne i)

variable [CharP K 2] (h : q.parameters.RootSpaces)
include h

theorem rho_mem : d.rootSum ∈ d.Λ := (q.rhoIndex h).property

theorem supplement (ha : d.Dominant a) (hy : F.Realized (-d.w₀ a)) :
    ∃ (k : ℕ) (c : F.P), F.Realized c ∧ a+c = k • d.rootSum := by
  let i : d.Λ := ⟨_,q.pair_mem ha⟩
  obtain ⟨k,j,he⟩ := (regularWeight_chamber h.support.signed q.opposes).cofinal i
  refine ⟨k,-d.w₀ a+j.val,hy.add (q.realizes j),?_⟩
  rw [← add_assoc]
  exact congrArg (fun z : d.Λ => z.val) he

theorem first_shift (ha : d.Dominant a) (hx : x ∈ d.inducedSpace a)
    (hy : y ∈ d.inducedSpace (-d.w₀ a)) (hn : y ≠ 0) :
    ∃ k : ℕ, q.Lifts (k • d.rootSum + a) x y := by
  obtain ⟨k,c,hc,he⟩ := q.supplement h ha (q.normalized_minor hy hn)
  have hh := (((q.single_left hx).mul (q.single_minor hc)).mul (q.single_right hy)).lifts
  rw [he,mul_one,mul_one,one_mul,one_mul] at hh
  exact ⟨k,hh⟩

end
end CharTwo.AffineGroup.Flag.Data.SectionData
