import CharTwo.VertexDirectGrading

/-!
# Finite homogeneous presentations and their relation modules

The shifts in an arbitrary finite homogeneous generating family give
projections on the free module. A homogeneous presentation asks only
that these preserve the relations. Over a Noetherian ring the relation
module has a finite homogeneous generating family again.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R M ι : Type} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] {U : IndexedAlgebra K R ℤ} (L : Internal U)
    [Fintype ι] (w : ι → ℤ)

def part (q : ℤ) (x : ι → R) (i : ι) : R := L.proj (q-w i) (x i)

def support (x : ι → R) : Finset ℤ :=
  Finset.univ.biUnion fun i => (L.indices (x i)).image (· + w i)

theorem parts_sum (x : ι → R) : ∑ q ∈ support L w x, part L w q x = x := by
  funext i
  rw [Finset.sum_apply]
  have h : (L.indices (x i)).image (· + w i) ⊆ support L w x :=
    Finset.subset_biUnion_of_mem (fun b => (L.indices (x b)).image (· + w b)) (Finset.mem_univ i)
  rw [← Finset.sum_subset h,Finset.sum_image (by intro a _ b _ he; exact add_right_cancel he)]
  · simp only [part,add_sub_cancel_right]
    exact (L.decompose (x i)).choose_spec
  intro q _ hq
  have hab : q-w i ∉ L.indices (x i) :=
    fun e => hq (Finset.mem_image.mpr ⟨q-w i,e,sub_add_cancel q (w i)⟩)
  exact congrArg Subtype.val (L.absent hab)

structure Presentation (L : Internal U) (M : Type) [AddCommGroup M] [Module R M] where
  index : Type
  [finite : Fintype index]
  weight : index → ℤ
  vector : index → M
  onto : Function.Surjective (Fintype.linearCombination R vector)
  relation : ∀ x, Fintype.linearCombination R vector x = 0 →
    ∀ q, Fintype.linearCombination R vector (part L weight q x) = 0

attribute [instance] Presentation.finite

variable {L w}

def sourcePresentation (L : Internal U) (m : ℕ) : Presentation L (Source U m) where
  index := Fin 1
  weight _ := 0
  vector _ := 1
  onto := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ x
    refine ⟨fun _ => a,?_⟩
    rw [Fintype.linearCombination_apply,Fin.sum_univ_one,←Algebra.algebraMap_eq_smul_one]
    rfl
  relation := by
    intro x hx q
    rw [Fintype.linearCombination_apply,Fin.sum_univ_one,←Algebra.algebraMap_eq_smul_one] at hx ⊢
    rw [part,sub_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (proj_power L (Ideal.Quotient.eq_zero_iff_mem.mp hx) q)

namespace Presentation
variable (P : Presentation L M)

abbrev form : (P.index → R) →ₗ[R] M := Fintype.linearCombination R P.vector
abbrev relations := P.form.ker

def component (q : ℤ) (x : P.relations) : P.relations :=
  ⟨part L P.weight q x.val,P.relation x.val x.property q⟩

theorem component_sum (x : P.relations) :
    ∑ q ∈ support L P.weight x.val, P.component q x = x := by
  apply Subtype.ext
  change P.relations.subtype _ = _
  rw [map_sum]
  exact parts_sum L P.weight x.val

def Pure (q : ℤ) (x : P.relations) : Prop := ∀ i, x.val i ∈ U.space (q-P.weight i)

theorem component_pure (q : ℤ) (x : P.relations) : P.Pure q (P.component q x) :=
  fun _ => L.homogeneous _ _

theorem homogeneous_family [IsNoetherianRing R] :
    ∃ (σ : Type) (_ : Fintype σ) (u : σ → ℤ) (v : σ → P.relations),
      (∀ s, P.Pure (u s) (v s)) ∧ Function.Surjective (Fintype.linearCombination R v) := by
  classical
  let := Module.Finite.of_fg (IsNoetherian.noetherian P.relations)
  obtain ⟨n,x,hx⟩ := Module.Finite.exists_fin (R := R) (M := ↥P.relations)
  let σ := Σ i : Fin n, ↥(support L P.weight (x i).val)
  let v (s : σ) := P.component s.2.val (x s.1)
  refine ⟨σ,inferInstance,fun s => s.2.val,v,fun s => P.component_pure _ _,?_⟩
  have hw : ⊤ ≤ Submodule.span R (Set.range v) := by
    rw [←hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [←P.component_sum (x i)]
    refine Submodule.sum_mem _ fun q hq => Submodule.subset_span ?_
    exact ⟨⟨i,⟨q,hq⟩⟩,rfl⟩
  intro y
  obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (hw (show y ∈ (⊤ : Submodule R P.relations) from Submodule.mem_top))
  exact ⟨r,(Fintype.linearCombination_apply R v r).trans hr⟩

end Presentation
end
end CharTwo.Canonical.Direct
