import CharTwo.VertexStageFamily

/-!
# Dimension shift through a finite presentation

A primitive on the free cover relates a class on the module to a class
one degree lower on its relations. The relation is linear and single-valued
in the direction from lower to higher Ext, including the step out of Hom.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct
set_option autoImplicit false
variable {K R M : Type} [Field K] [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
    {U : IndexedAlgebra K R ℤ} {L : Internal U} (P : Presentation L M) {n : ℕ}

def quotient (K R M : Type) [Field K] [CommRing R] [Algebra K R] [AddCommGroup M]
    [Module R M] (n : ℕ) : extCycles K R M n →ₗ[R] Ext K R M n :=
  (extBoundaries K R M n).mkQ

def lifts (n : ℕ) : Submodule R
    (↥(extCycles K R M (n+1)) × ((P.index → R) →ₗ[R] I K R (n+1))) where
  carrier := {t | ∀ r, differential K R (n+1) (t.2 r) = t.1.val (P.form r)}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro a b ha hb r
    change differential K R (n+1) (a.2 r + b.2 r) =
      a.1.val (P.form r) + b.1.val (P.form r)
    rw [map_add,ha,hb]
  smul_mem' := by
    intro c a ha r
    exact (map_smul (differential K R (n+1)) c (a.2 r)).trans
      (congrArg (c • ·) (ha r))

theorem lift_cycle [CharP K 2] (z : extCycles K R M (n+1)) :
    ∃ b : (P.index → R) →ₗ[R] I K R (n+1),
      ∀ r, differential K R (n+1) (b r) = z.val (P.form r) := by
  obtain ⟨y,hy⟩ := P.lift_generators z.val ((mem_extCycles _).mp z.property)
  refine ⟨Fintype.linearCombination R y,fun r => ?_⟩
  rw [Fintype.linearCombination_apply,Presentation.form,Fintype.linearCombination_apply,
    map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,hy]

def restriction (n : ℕ) : lifts P n →ₗ[R] extCycles K R P.relations n where
  toFun t := ⟨t.val.2.comp P.relations.subtype,(mem_extCycles _).mpr fun r => by
    rw [LinearMap.comp_apply,t.property,show P.form (P.relations.subtype r) = 0 from
      r.property,map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def down (n : ℕ) : lifts P n →ₗ[R] Ext K R P.relations n :=
  (quotient K R P.relations n).comp (restriction P n)

def up (n : ℕ) : lifts P n →ₗ[R] Ext K R M (n+1) :=
  (quotient K R M (n+1)).comp ((LinearMap.fst _ _ _).comp (lifts P n).subtype)

theorem primitive (t : lifts P n) (h : down P n t = 0) :
    ∃ B : (P.index → R) →ₗ[R] I K R n, ∀ x : P.relations,
      differential K R n (B x.val) = t.val.2 x.val := by
  have hz : restriction P n t ∈ extBoundaries K R P.relations n :=
    (Submodule.Quotient.mk_eq_zero _).mp h
  cases n with
  | zero =>
    rw [extBoundaries,ite_eq_left rfl,Submodule.mem_bot] at hz
    exact ⟨0,fun x => (map_zero _).trans
      (LinearMap.congr_fun (congrArg Subtype.val hz) x).symm⟩
  | succ n =>
    obtain ⟨b,hb⟩ := (mem_extBoundaries _).mp hz
    obtain ⟨B,hB⟩ := P.extend_primitive b (fun e => False.elim (Nat.succ_ne_zero _ e))
    exact ⟨B,fun x => (congrArg (differential K R (n+1)) (LinearMap.congr_fun hB x)).trans
      (hb x)⟩

theorem shift [CharP K 2] (t : lifts P n) (h : down P n t = 0) : up P n t = 0 := by
  obtain ⟨B,hB⟩ := primitive P t h
  obtain ⟨b,hb⟩ := P.descend (t.val.2 - (differential K R n).comp B)
    (fun r => sub_eq_zero.mpr (hB r).symm)
  apply (Submodule.Quotient.mk_eq_zero (extBoundaries K R M (n+1))).mpr
  refine (mem_extBoundaries _).mpr ⟨b,fun x => ?_⟩
  obtain ⟨r,rfl⟩ := P.onto x
  change differential K R (n+1) (b (P.form r)) = t.val.1.val (P.form r)
  rw [hb,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,
    square,sub_zero,t.property]

end
end CharTwo.Canonical.Stage
