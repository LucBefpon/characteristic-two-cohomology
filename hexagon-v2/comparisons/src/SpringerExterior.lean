import SpringerDifferentials
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Universal exterior forms

An explicit exterior power with the defining universal property for
mathlib's AlternatingMap, including in characteristic two. Its dual
is canonically the module of scalar-valued alternating maps.
-/
noncomputable section
namespace SpringerExterior
open SpringerDifferentials Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 140000

variable (R ι V : Type) [CommRing R] [AddCommGroup V] [Module R V]

inductive Relation : ((ι → V) →₀ R) → Prop where
  | add [DecidableEq ι] (x : ι → V) (i : ι) (a b : V) :
      Relation (Finsupp.single (update x i (a+b)) 1 -
        (Finsupp.single (update x i a) 1 + Finsupp.single (update x i b) 1))
  | smul [DecidableEq ι] (x : ι → V) (i : ι) (c : R) (a : V) :
      Relation (Finsupp.single (update x i (c • a)) 1 - c • Finsupp.single (update x i a) 1)
  | alt (x : ι → V) (i j : ι) (h : x i = x j) (hne : i ≠ j) : Relation (Finsupp.single x 1)

def relations : Set ((ι → V) →₀ R) := {z | Relation R ι V z}

abbrev Exterior := Presented (relations R ι V)

def wedge : AlternatingMap R V (Exterior R ι V) ι where
  toFun := gen (relations R ι V)
  map_update_add' x i a b := by
    have h := zero_of_rel (relations R ι V) (Relation.add x i a b)
    rw [map_sub,map_add,sub_eq_zero] at h
    exact h
  map_update_smul' x i c a := by
    have h := zero_of_rel (relations R ι V) (Relation.smul x i c a)
    rw [map_sub,map_smul,sub_eq_zero] at h
    exact h
  map_eq_zero_of_eq' x i j h he := zero_of_rel (relations R ι V) (Relation.alt x i j h he)

variable {R ι V} {W : Type} [AddCommGroup W] [Module R W]

theorem universal (g : AlternatingMap R V W ι) :
    ∃! f : Exterior R ι V →ₗ[R] W, ∀ x, f (wedge R ι V x) = g x := by
  apply SpringerDifferentials.extend (relations R ι V) g
  intro r hr
  cases hr with
  | add x i a b => simp only [map_sub,map_add,Finsupp.linearCombination_single,
      one_smul,AlternatingMap.map_update_add,sub_self]
  | smul x i c a => simp only [map_sub,map_smul,Finsupp.linearCombination_single,
      one_smul,AlternatingMap.map_update_smul,sub_self]
  | alt x i j h he => rw [Finsupp.linearCombination_single,one_smul,g.map_eq_zero_of_eq x h he]

def dual (R ι V : Type) [CommRing R] [AddCommGroup V] [Module R V] :
    Module.Dual R (Exterior R ι V) ≃ₗ[R] AlternatingMap R V R ι := by
  let v : Module.Dual R (Exterior R ι V) →ₗ[R] AlternatingMap R V R ι :=
    { toFun f := f.compAlternatingMap (wedge R ι V)
      map_add' _ _ := AlternatingMap.ext fun _ => rfl
      map_smul' _ _ := AlternatingMap.ext fun _ => rfl }
  refine LinearEquiv.ofBijective v ⟨?_,?_⟩
  · intro f g h
    exact gen_ext (relations R ι V) fun x => congrArg (fun a : AlternatingMap R V R ι => a x) h
  intro g
  obtain ⟨f,hf,_⟩ := universal g
  exact ⟨f,AlternatingMap.ext hf⟩

#print axioms wedge
#print axioms universal
#print axioms dual
end SpringerExterior
