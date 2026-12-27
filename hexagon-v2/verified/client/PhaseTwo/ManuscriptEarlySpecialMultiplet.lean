import PhaseTwo.ManuscriptEarlySpecialSingle

/-! # The complete minuscule section from the normalizer translates -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open PhaseTwo.Manuscript.Hull
open scoped TensorProduct DirectSum
variable {A B C : Type} [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {S : Subalgebra K B}
    {a b : F.P} {m l : ℤ} {x y z w : B}

open CharTwo.Spin

theorem produce_weight {i : Label d m} (f : d.nabla i.val) (hf : f ∈ weightSpace d i.val b)
    {g : G.Point K} {v : F.P ≃ₗ[ℤ] F.P} (hg : F.Implements g v.toLinearMap)
    (he : i.val = v b) (hs : X.rep.onPoints g⁻¹ x ∈ S) (hl : Single X.rep i x f z) :
    ∃ y ∈ S, Single X.rep i x f y := by
  have hh : inducedAct d.weights i.val g f ∈ weightSpace d i.val i.val := by
    have ht := ((nabla_weightSpace_equiv_of_implements d i.val b hg) ⟨f,hf⟩).property
    change inducedAct d.weights i.val g f ∈ weightSpace d i.val (v b) at ht
    rwa [← he] at ht
  have ha := single_high (single_acted hl g) hh
  have hb := single_acted ha g⁻¹
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_smul] at hb
  exact ⟨_,S.smul_mem hs _,hb⟩

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem produce_minuscule (h : Full d X.rep ⊤)
    (hm : IsMinuscule d a) (hx : x ∈ Highest d X.rep a)
    (hs : ∀ w ∈ d.reflections, ∃ g, F.Implements g w ∧ X.rep.onPoints g⁻¹ x ∈ S) :
    Produces d X S a x := by
  let i : Label d (d.height a) := ⟨a,rfl⟩
  let sep := G.separating_of_smooth red.smooth
  have hsp : d.weights.Split (inducedAct d.weights a) := by
    simpa only [Induced.onPoints sep d.weights a] using d.split (Induced.rep sep d.weights a)
  have hw (b : F.P) (f : d.nabla a) (hf : f ∈ weightSpace d a b) :
      ∃ y ∈ S, Single X.rep i x f y := by
    by_cases h0 : f = 0
    · subst f
      refine ⟨0,S.zero_mem,Submodule.zero_mem _,fun j g => ?_⟩
      rw [map_zero]
      split <;> simp
    have ho := minuscule_weight_mem_weylOrbit d red (IsMinuscule.noSmallerDominant d red hm) hf h0
    obtain ⟨w,hw,he⟩ := (mem_weylOrbit_iff d).mp (mem_weylOrbit_symm d ho)
    obtain ⟨g,hg,hs⟩ := hs w hw
    obtain ⟨e,he',_⟩ := reflections_equiv d hw
    obtain ⟨z,_,hl⟩ := h _ i x Submodule.mem_top hx f
    exact produce_weight (i := i) f hf (v := e) (g := g) (he'.symm ▸ hg)
      (by change a = e.toLinearMap b;rw [he',he]) hs hl
  intro f
  rw [← hsp.sum_proj f]
  generalize hsp.support f = t
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨0,S.zero_mem,Submodule.zero_mem _,fun j g => ?_⟩
    rw [map_zero]
    split <;> simp
  | insert b t hb ih =>
    obtain ⟨z,hz,hz'⟩ := hw b _ (hsp.weight_proj b f)
    obtain ⟨y,hy,hy'⟩ := ih
    rw [Finset.sum_insert hb]
    refine ⟨z+y,S.add_mem hz hy,Submodule.add_mem _ hz'.1 hy'.1,fun j g => ?_⟩
    rw [map_add,hz'.2,hy'.2]
    split_ifs <;> simp_all only [Submodule.coe_add,Pi.add_apply,add_smul,add_zero,i]

end
end PhaseTwo.Manuscript.Special
