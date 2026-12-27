import CharTwo.VertexWeightedSystem
import CharTwo.VertexKoszulChain

/-!
# Common denominators for finite modules over domains

A finite module over a domain admits coordinates in a linearly
independent subfamily after multiplication by a fixed nonzero scalar.
The denominator is independent of the element and of the ideals to
which the construction will be applied.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

set_option autoImplicit false

variable {S M B : Type} [CommRing S] [AddCommGroup M] [Module S M]

theorem extend [Fintype B] {v : B → M} {x : M} (hv : LinearIndependent S v)
    (hx : ∀ c : S, c • x ∈ Submodule.span S (Set.range v) → c = 0) :
    LinearIndependent S (fun i : Option B => i.elim x v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  rw [Fintype.sum_option] at ha
  change a none • x + ∑ i, a (some i) • v i = 0 at ha
  have h0 : a none = 0 := by
    apply hx
    rw [eq_neg_of_add_eq_zero_left ha]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
  rw [h0,zero_smul,zero_add] at ha
  rintro (_|i)
  · exact h0
  exact Fintype.linearIndependent_iff.mp hv (fun i => a (some i)) ha i

theorem finite_denominator (S : Type) [CommRing S] [IsDomain S] [Module S M] (T : Finset M) :
    ∃ (B : Type) (_ : Fintype B) (v : B → M) (c : S), c ≠ 0 ∧ LinearIndependent S v ∧
      ∀ x ∈ T, c • x ∈ Submodule.span S (Set.range v) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Empty,inferInstance,Empty.elim,1,one_ne_zero,linearIndependent_empty_type,
      fun x hx => False.elim (Finset.notMem_empty _ hx)⟩
  | @insert x T _ ih =>
    obtain ⟨B,hB,v,c,hc,hv,hd⟩ := ih
    let U := Submodule.span S (Set.range v)
    by_cases h : ∃ a : S, a ≠ 0 ∧ a • x ∈ U
    · obtain ⟨a,ha,hx⟩ := h
      refine ⟨B,hB,v,c*a,mul_ne_zero hc ha,hv,fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl|hy
      · rw [mul_smul]
        exact U.smul_mem _ hx
      rw [mul_comm,mul_smul]
      exact U.smul_mem _ (hd y hy)
    let w : Option B → M := fun i => i.elim x v
    refine ⟨Option B,inferInstance,w,c,hc,extend hv (fun a ha =>
      by_contra fun hn => h ⟨a,hn,ha⟩),fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none,rfl⟩)
    have hm : U ≤ Submodule.span S (Set.range w) :=
      Submodule.span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨some i,rfl⟩)
    exact hm (hd y hy)

theorem denominator (S M : Type) [CommRing S] [IsDomain S] [AddCommGroup M]
    [Module S M] [Module.Finite S M] :
    ∃ (B : Type) (_ : Fintype B) (v : B → M) (c : S), c ≠ 0 ∧ LinearIndependent S v ∧
      ∀ x : M, ∃ a : B → S, ∑ i, a i • v i = c • x := by
  obtain ⟨T,hT⟩ := Module.Finite.fg_top (R := S) (M := M)
  obtain ⟨B,hB,v,c,hc,hv,hd⟩ := finite_denominator S T
  refine ⟨B,hB,v,c,hc,hv,fun x => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun S).mp
  have hx : x ∈ Submodule.span S (T : Set M) := by rw [hT];trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact hd y hy
  | zero => rw [smul_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_comm];exact Submodule.smul_mem _ _ hx

theorem sum_eq [Fintype B] {v : B → M} (hv : LinearIndependent S v) {a b : B → S}
    (h : ∑ i, a i • v i = ∑ i, b i • v i) : a = b := by
  have he : ∑ i, (a i - b i) • v i = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,h,sub_self]
  exact funext fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ he i)

end CharTwo.Vertex.FRegular

noncomputable section
namespace CharTwo.Vertex.FRegular

set_option autoImplicit false

theorem coordinates (S M : Type) [CommRing S] [IsDomain S] [AddCommGroup M]
    [Module S M] [Module.Finite S M] :
    ∃ (B : Type) (_ : Fintype B) (v : B → M) (c : S) (f : M →ₗ[S] B → S), c ≠ 0 ∧
      ∀ x : M, ∑ i, f x i • v i = c • x := by
  obtain ⟨B,hB,v,c,hc,hv,hd⟩ := denominator S M
  choose a ha using hd
  refine ⟨B,hB,v,c,⟨⟨a,?_⟩,?_⟩,hc,ha⟩
  · intro x y
    apply sum_eq hv
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,ha,smul_add]
  intro t x
  apply sum_eq hv
  simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,ha]
  rw [smul_comm]

end CharTwo.Vertex.FRegular
