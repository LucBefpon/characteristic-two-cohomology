import CharTwo.MiddleStage
import CharTwo.MinorExistence

/-!
# Leading tensors with one normalized factor

The one-sided lift is an actual translate of an induced section.
The entire matrix row may then be translated in either variable.
-/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)
  {a b c : F.P} {x y : A} {u v : G.Point K}


theorem middle_single {z : K}
    (h : ∀ t, G.regular x (u⁻¹*(F.T.τ t)⁻¹*q.representative.n*v) = (character a t : K) * z)
    (b : F.P) : q.middle b x u v = if b = a then z else 0 := by
  let S := d.regular_split.support (G.regularL u x)
  let S' := insert a (insert b S)
  apply Lattice.coefficient_eq (K := K) S' (fun i => q.middle i x u v)
    (fun i => if i = a then z else 0) _ b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  intro t
  simp only [smul_eq_mul]
  rw [← Finset.sum_subset (show S ⊆ S' from fun j hj =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
    (f := fun i => (character i t : K) * q.middle i x u v)
    (fun j _ hj => by rw [q.middle_outside hj,mul_zero])]
  rw [show S = _ from rfl,middle_sum,h,Finset.sum_eq_single_of_mem a (Finset.mem_insert_self _ _),
    ite_eq_left rfl]
  intro j _ hj
  rw [ite_eq_right hj,mul_zero]

theorem middle_section (hx : x ∈ d.inducedSpace a)
    (u : G.Point K) (hv : v ∈ F.U) (b : F.P) :
    q.middle b (G.regularR q.representative.n x) u v =
      if b = a then G.regular x u⁻¹ else 0 := by
  apply q.middle_single
  intro t
  rw [G.regular_right]
  have he : u⁻¹*(F.T.τ t)⁻¹*q.representative.n*v*q.representative.n =
      u⁻¹*(F.T.τ t)⁻¹*(q.cell.n*v⁻¹*q.cell.n)⁻¹ := by
    rw [mul_inv_rev,mul_inv_rev,inv_inv,q.cell.inv,mul_assoc,mul_assoc,mul_assoc,mul_assoc]
    rfl
  rw [he,(d.mem_inducedSpace.mp hx).2.1 _ _ (q.cell.opposite _ (unipotents_inv hv)),
    (d.mem_inducedSpace.mp hx).2.2 _ _ ⟨t,rfl⟩]
  exact congrArg (· * _) (F.T.χ_apply a t)

theorem lifts_left (hx : x ∈ d.inducedSpace a) : q.Lifts a x 1 := by
  refine ⟨G.regularR q.representative.n x,fun u _ v hv => ?_,fun u _ v hv b _ hn => ?_⟩
  · rw [q.middle_section hx u hv,ite_eq_left rfl,map_one,Pi.one_apply,mul_one]
  rw [q.middle_section hx u hv,ite_eq_right hn]

theorem lifts_right (hy : y ∈ d.inducedSpace (-d.w₀ a)) : q.Lifts a 1 y := by
  have h := (q.lifts_left hy).swap
  rwa [map_neg,q.representative.involution,neg_neg] at h

include q in
theorem normalized_minor (hx : x ∈ d.inducedSpace a) (hn : x ≠ 0) : F.Realized a := by
  obtain ⟨l⟩ := normal_section q.big (q.parameters.contracts q.positive)
    ((inducedSpace_nonzero_iff q.big (i := a)).mp (by
      intro he
      rw [he,Submodule.mem_bot] at hx
      exact hn hx))
  obtain ⟨r,hr⟩ := l.f.property.1
  change G.regular r = l.f.val at hr
  have hm : r ∈ d.inducedSpace a := d.mem_inducedSpace.mpr (hr.symm ▸ l.f.property)
  obtain ⟨he,hl⟩ := (Cartier.induced_iff q.separates).mp hm
  refine ⟨r,?_,?_,he,hl⟩
  · rw [← G.regular_one,hr,l.norm]
  intro u hu
  apply q.big.regular_injective
  funext g
  rw [G.regular_left,hr]
  exact congrArg (fun f : G.Induced d.weights a => f.val g) (l.fixed u hu)

omit [IsAlgClosed K] in
theorem on_upper_minor {r : A} (hr : F.Minor a r) (u : G.Point K) (hu : u ∈ F.U) :
    G.regular r u = 1 := by
  have he := congrArg (fun z => G.regular z 1) (hr.upper _ (unipotents_inv hu))
  rwa [regular_left,inv_inv,mul_one,regular_one,hr.norm] at he

theorem lifts_translate (hx : F.Minor a x) (hy : y ∈ d.inducedSpace (-d.w₀ a))
    (g : G.Point K) : q.Lifts a (G.regularL g x) y := by
  have h : q.Lifts a x y := (q.lifts_right hy).congr
    (fun u hu => by rw [map_one,Pi.one_apply,on_upper_minor hx u hu]) (fun _ _ => rfl)
  have ht := h.move (hx.induced q.separates) hy g 1
  rwa [map_one,one_apply_eq_self] at ht

end
end CharTwo.AffineGroup.Flag.Data.SectionData
