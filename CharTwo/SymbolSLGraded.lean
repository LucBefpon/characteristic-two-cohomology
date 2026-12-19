import CharTwo.SymbolSLTate
import CharTwo.SymbolLift
import CharTwo.SymbolClasses

/-!
# Associated graded at the actual Tate filtration

Reading the homogeneous part of a polynomial gives the inverse of
the symbol map for the two off-diagonal generators.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
open MvPolynomial Symbol Local
variable (K : Type) [Field K] [CharP K 2]

theorem reverse_order {n : ℕ} {x : (group K).T} (h : x ∈ (group K).F n) :
    (tate K).symm x ∈ O K ^ n :=
  (tate_order K _ _).mp (by rw [AlgEquiv.apply_symm_apply];exact h)

def parts : OnPieces (group K).F (P K) where
  val n x _ := homogeneousComponent n ((tate K).symm x)
  add n a b _ _ := by rw [map_add,map_add]
  kill n x _ h := high_component (reverse_order K h)

theorem part_term {n : ℕ} {x : (group K).T} (h : x ∈ (group K).F n) :
    (parts K).lift (term (group K).F n x h) = homogeneousComponent n ((tate K).symm x) :=
  (parts K).lift_term _ _ h

def read : (group K).GrT →ₐ[K] P K where
  toRingHom := ringOfTerms (parts K).lift (by
    rw [← term_one (group K).F (mem_zero _ _),part_term,map_one]
    exact hom_component_self (isHomogeneous_one _ _)) (by
    intro n m x y hx hy
    rw [term_mul,part_term,part_term,part_term,map_mul]
    exact leading_mul (reverse_order K hx) (reverse_order K hy))
  commutes' c := by
    change (parts K).lift (algebraMap K (group K).GrT c) = _
    rw [gr_algebraMap,part_term,AlgEquiv.commutes,← C_eq_algebraMap]
    exact hom_component_self (isHomogeneous_C _ _)

theorem read_term {n : ℕ} {x : (group K).T} (h : x ∈ (group K).F n) :
    read K (term (group K).F n x h) = homogeneousComponent n ((tate K).symm x) :=
  part_term K h

theorem read_proj (q : ℕ) (x : (group K).GrT) :
    read K (proj (group K).F q x) = homogeneousComponent q (read K x) := by
  induction x using gr_induction (group K).F with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hom n x hx =>
    rw [proj_term,read_term,hom_component (component_hom _ _)]
    split
    · exact read_term K hx
    · exact map_zero _

theorem read_injective : Function.Injective (read K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨r,rfl⟩ := grMk_surjective _ x
  apply (grMk_eq_zero_iff _ _).mpr
  intro n
  have e := read_proj K n (grMk _ r)
  rw [proj_grMk,read_term,hx,map_zero] at e
  have h := remainder (reverse_order K (coeff_mem _ r n))
  rw [e,sub_zero] at h
  simpa only [AlgEquiv.apply_symm_apply] using tate_raises K h

theorem read_homogeneous {n : ℕ} {p : P K} (hp : p.IsHomogeneous n) :
    read K (term (group K).F n (tate K p) (tate_raises K (homogeneous_origin hp))) = p := by
  rw [read_term,AlgEquiv.symm_apply_apply,hom_component_self hp]

theorem read_surjective : Function.Surjective (read K) := by
  intro p
  change p ∈ (read K).range
  rw [← sum_homogeneousComponent p]
  exact sum_mem fun i _ => ⟨_,read_homogeneous K (component_hom i p)⟩

/-- The associated graded polynomial algebra with the two variables in degree one. -/
def graded : P K ≃ₐ[K] (group K).GrT :=
  (AlgEquiv.ofBijective (read K) ⟨read_injective K,read_surjective K⟩).symm

theorem read_graded (p : P K) : read K (graded K p) = p :=
  (graded K).symm_apply_apply _

theorem graded_homogeneous {n : ℕ} {p : P K} (hp : p.IsHomogeneous n) :
    graded K p = term (group K).F n (tate K p) (tate_raises K (homogeneous_origin hp)) :=
  read_injective K ((read_graded K p).trans (read_homogeneous K hp).symm)

theorem graded_degree (n : ℕ) (p : P K) :
    graded K p ∈ grade K (group K).F n ↔ p.IsHomogeneous n := by
  rw [mem_grade]
  constructor
  · rintro ⟨x,hx,he⟩
    have h := congrArg (read K) he
    rw [read_term,read_graded] at h
    exact h ▸ component_hom _ _
  intro hp
  exact ⟨_,_,(graded_homogeneous K hp).symm⟩

end
end CharTwo.SL2
