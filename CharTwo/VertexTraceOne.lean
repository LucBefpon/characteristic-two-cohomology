import CharTwo.VertexCellTrace

/-!
# A normalized Cartier section

At zero inducing weight the bound on the vanishing order at the
identity forces the section to be constant. The gallery computation
therefore gives a section with Cartier trace identically one.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open CharTwo.AffineGroup.Cartier Vertex Vertex.FRegular MvPolynomial
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {r : d.RootGroups} {x : A}

namespace SectionData
variable (p : d.SectionData)
include p in
omit [CharP K 2] in
theorem normalized_zero (hx : x ∈ d.inducedSpace 0) (he : G.regular x 1 = 1) :
    x = 1 := by
  apply sub_eq_zero.mp
  refine inducedSpace_zero p.big (p.parameters.contracts p.positive) p.representative
    (p.opposes.reverses p.representative)
    ((d.inducedSpace 0).sub_mem hx inducedSpace_one) (n := 1) ?_ ?_
  · rw [d.height_zero]
    decide
  rw [pow_one,G.mem_m,map_sub,map_one,sub_eq_zero]
  rwa [G.regular_apply,Point.one_eval,Algebra.algebraMap_self_apply] at he

variable [Algebra.FiniteType K A]

theorem trace_one (h : p.parameters.RootSpaces) (hr : d.NoDouble)
    (hc : F.T.SelfCentralizing) (s : G.Smooth) :
    ∃ x y : A, x ∈ d.inducedSpace d.rootSum ∧ y ∈ d.inducedSpace d.rootSum ∧
      p.parameters.upperChart y = p.parameters.upperChart x ^ 2 ∧
      p.parameters.traceOp x = 1 ∧ cartier K ↥d.roots (p.parameters.upperChart x) = 1 := by
  obtain ⟨x,y,l,hx,hy,hxy,hl,hu,he⟩ := p.nonzero_trace h hr hc s
  rw [h.trace_order hl hu] at he
  have hx' : x ∈ d.inducedSpace (d.rootSum+(0+0)) := by rw [add_zero,add_zero];exact hx
  have ht : p.parameters.traceOp x = 1 := by
    apply p.normalized_zero
    · rw [induced_iff p.separates]
      exact ⟨by simpa only [add_zero] using
        RootGroups.RootSpaces.trace_eigen p.separates p.parameters hx',h.trace_lower hc p.separates hx'⟩
    exact frobenius_inj K 2 (by rw [frobenius_def,frobenius_def,one_pow,he])
  refine ⟨x,y,hx,hy,hxy,ht,frobenius_inj _ 2 ?_⟩
  rw [frobenius_def,frobenius_def,one_pow,← h.trace_on_chart p.separates,ht,map_one]

end SectionData

namespace RootGroups

omit [IsAlgClosed K] [CharP K 2] in
theorem axis_line (r : d.RootGroups) (i : d.roots) (t : K) :
    r.upperWord (Function.update 0 i t) = (r.root _ i.property).plus.u t := by
  let z := Function.update (0 : ↥d.roots → K) i t
  have he (l : List ↥d.roots) (hi : i ∈ l) (hl : l.Nodup) :
      r.factors l z = (r.root _ i.property).plus.u t := by
    induction l with
    | nil => contradiction
    | cons j l ih =>
      obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hl
      rw [factors,List.map_cons,List.prod_cons]
      by_cases h : j = i
      · subst j
        rw [show z i = t from Function.update_self _ _ _,mul_eq_left]
        apply List.prod_eq_one
        rintro _ hb
        obtain ⟨b,hbl,rfl⟩ := List.mem_map.mp hb
        have hbi : b ≠ i := fun e => hn (e ▸ hbl)
        rw [show z b = 0 from Function.update_of_ne hbi _ _,Parameter.zero]
      rw [show z j = 0 from Function.update_of_ne h _ _,Parameter.zero,one_mul]
      exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h)) hnd
  exact he _ (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)

theorem axis_coeff (r : d.RootGroups) (sep : G.separating) (i : d.roots) (x : A) :
    (r.upperChart x).coeff (Finsupp.single i 1) = G.regular (r.E i x) 1 := by
  obtain ⟨q,hq,hd⟩ := axis_derivative (r.upperChart x) 0 i
  have he : q = (r.root _ i.property).plus.path.eval x := by
    apply Polynomial.funext
    intro t
    rw [hq,Pi.zero_apply,zero_add,r.upperChart_at,r.axis_line,← Point.specializeAt_eval,
      Parameter.path_at]
    rfl
  rw [aeval_zero,Algebra.algebraMap_self_apply,constantCoeff_eq,coeff_pderiv,
    zero_add,Finsupp.zero_apply,Nat.cast_zero,zero_add,mul_one] at hd
  rw [← hd,he,E,parameter_value sep,inv_one,map_one G.regularL,one_apply_eq_self]

omit [CharP K 2] in
theorem upper_homogeneous (r : d.RootGroups) {a b : F.P}
    (hx : x ∈ d.inducedSpace a) (he : x ∈ d.weights.eig G.regularL b) :
    Polar.Covariant (fun i : d.roots => i.val) (a-b) (r.upperChart x) := by
  intro t z
  rw [upperChart_at,upperChart_at,r.word_torus,d.inducedSpace_value hx he]

theorem axis_witness (r : d.RootGroups) (sep : G.separating) {a : F.P}
    (hx : x ∈ d.inducedSpace a) (i : d.roots) (hi : r.E i x ≠ 0) :
    ∃ y ∈ d.inducedSpace a, (r.upperChart y).coeff (Finsupp.single i 1) ≠ 0 := by
  by_contra! hn
  apply hi
  apply sep
  intro g
  have he := hn _ (d.inducedSpace_stable _ g⁻¹ _ hx)
  rw [r.axis_coeff sep,E,commute sep,G.regular_left,inv_inv,mul_one] at he
  rw [← G.regular_apply,E,he,map_zero]

theorem covariant_axis (r : d.RootGroups) (sep : G.separating) {a : F.P}
    (hx : x ∈ d.inducedSpace a) (i : d.roots) (hi : r.E i x ≠ 0) :
    ∃ y ∈ d.inducedSpace a, (r.upperChart y).coeff (Finsupp.single i 1) = 1 ∧
      Polar.Covariant (fun j : d.roots => j.val) i.val (r.upperChart y) := by
  obtain ⟨z,hz,hz'⟩ := r.axis_witness sep hx i hi
  obtain ⟨b,hb⟩ : ∃ b, (r.upperChart (d.regular_split.proj b z)).coeff (Finsupp.single i 1) ≠ 0 := by
    by_contra! hn
    apply hz'
    rw [← d.regular_split.sum_proj z,map_sum,coeff_sum]
    exact Finset.sum_eq_zero (fun b _ => hn b)
  let v := d.regular_split.proj b z
  let c := (r.upperChart v).coeff (Finsupp.single i 1)
  have hv := d.regular_split.proj_mem (fun t _ => d.inducedSpace_stable _ t) hz b
  have hw := d.regular_split.weight_proj b z
  let y := c⁻¹ • v
  have hy : y ∈ d.inducedSpace a := Submodule.smul_mem _ _ hv
  have he : y ∈ d.weights.eig G.regularL b := Submodule.smul_mem _ _ hw
  have hc : (r.upperChart y).coeff (Finsupp.single i 1) = 1 := by
    rw [show y = _ from rfl,map_smul,coeff_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hb
  have hp := r.upper_homogeneous hy he
  have ht := hp.support (mem_support_iff.mpr (hc.trans_ne one_ne_zero))
  rw [Polar.weight_single,Nat.cast_one,one_smul] at ht
  exact ⟨y,hy,hc,ht.symm ▸ hp⟩

end RootGroups
end CharTwo.AffineGroup.Flag.Data
