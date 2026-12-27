import PhaseTwo.ManuscriptPicardPoly
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Universal differentials for checking the canonical module

The pinned import set includes Derivation. We give a generators and
relations construction and verify its universal property for that
type. The free-presentation lemmas will also be used for exterior forms.
-/
noncomputable section
namespace SpringerDifferentials
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 130000

section Presentation
variable {R X V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (S : Set (X →₀ R))

abbrev Presented (S : Set (X →₀ R)) := (X →₀ R) ⧸ Submodule.span R S

def gen (x : X) : Presented S := (Submodule.span R S).mkQ (Finsupp.single x 1)

theorem zero_of_rel {z : X →₀ R} (hz : z ∈ S) : (Submodule.span R S).mkQ z = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hz)

theorem gen_span : Submodule.span R (Set.range (gen S)) = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨a,rfl⟩ := (Submodule.span R S).mkQ_surjective z
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single x r =>
    have h : r • gen S x ∈ Submodule.span R (Set.range (gen S)) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)
    rwa [gen,←map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] at h

theorem gen_ext {u v : Presented S →ₗ[R] V} (h : ∀ x, u (gen S x) = v (gen S x)) :
    u = v := by
  apply LinearMap.ext
  intro z
  have hz : z ∈ Submodule.span R (Set.range (gen S)) := by rw [gen_span]; trivial
  induction hz using Submodule.span_induction with
  | mem _ hx => obtain ⟨x,rfl⟩ := hx; exact h x
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul _ _ _ he => rw [map_smul,map_smul,he]

theorem extend (g : X → V) (hg : ∀ z ∈ S, Finsupp.linearCombination R g z = 0) :
    ∃! f : Presented S →ₗ[R] V, ∀ x, f (gen S x) = g x := by
  let l := Finsupp.linearCombination R g
  have hk : Submodule.span R S ≤ LinearMap.ker l :=
    Submodule.span_le.mpr fun _ hz => hg _ hz
  let f := (Submodule.span R S).liftQ l hk
  have hf (x : X) : f (gen S x) = g x := by
    change Finsupp.linearCombination R g (Finsupp.single x 1) = _
    rw [Finsupp.linearCombination_single,one_smul]
  exact ⟨f,hf,fun v hv => gen_ext S fun x => (hv x).trans (hf x).symm⟩

end Presentation

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

inductive Relation : (R →₀ R) → Prop where
  | add (a b : R) : Relation (Finsupp.single (a+b) 1 - (Finsupp.single a 1 + Finsupp.single b 1))
  | mul (a b : R) : Relation (Finsupp.single (a*b) 1 -
      (a • Finsupp.single b 1 + b • Finsupp.single a 1))
  | base (c : K) : Relation (Finsupp.single (algebraMap K R c) 1)

def relations : Set (R →₀ R) := {z | Relation K R z}

abbrev Ω := Presented (relations K R)

def d (x : R) : Ω K R := gen (relations K R) x

theorem d_add (x y : R) : d K R (x+y) = d K R x + d K R y := by
  have h := zero_of_rel (relations K R) (Relation.add x y)
  rw [map_sub,map_add,sub_eq_zero] at h
  exact h

theorem d_mul (x y : R) : d K R (x*y) = x • d K R y + y • d K R x := by
  have h := zero_of_rel (relations K R) (Relation.mul x y)
  rw [map_sub,map_add,map_smul,map_smul,sub_eq_zero] at h
  exact h

theorem d_base (c : K) : d K R (algebraMap K R c) = 0 :=
  zero_of_rel (relations K R) (Relation.base c)

def differential : Derivation K R (Ω K R) where
  toFun := d K R
  map_add' := d_add K R
  map_smul' c a := by
    rw [RingHom.id_apply,Algebra.smul_def,d_mul,d_base,smul_zero,add_zero,
      IsScalarTower.algebraMap_smul]
  map_one_eq_zero' := by
    change d K R 1 = 0
    simpa only [map_one] using d_base K R 1
  leibniz' := d_mul K R

theorem span : Submodule.span R (Set.range (d K R)) = ⊤ := gen_span (relations K R)

variable {K R} {V : Type} [AddCommGroup V] [Module R V]

theorem universal (g : R → V) (ha : ∀ x y, g (x+y) = g x + g y)
    (hm : ∀ x y, g (x*y) = x • g y + y • g x)
    (hc : ∀ c : K, g (algebraMap K R c) = 0) :
    ∃! f : Ω K R →ₗ[R] V, ∀ a, f (d K R a) = g a := by
  apply extend (relations K R) g
  intro r hr
  cases hr with
  | add a b => simp only [map_sub,map_add,Finsupp.linearCombination_single,one_smul,ha,sub_self]
  | mul a b => simp only [map_sub,map_add,map_smul,Finsupp.linearCombination_single,
      one_smul,hm,sub_self]
  | base c => rw [Finsupp.linearCombination_single,one_smul,hc]

theorem universal_derivation [Module K V] [IsScalarTower K R V] (D : Derivation K R V) :
    ∃! f : Ω K R →ₗ[R] V, ∀ a, f (differential K R a) = D a :=
  universal D (map_add D) D.leibniz D.map_algebraMap

#print axioms differential
#print axioms span
#print axioms universal
#print axioms universal_derivation
end SpringerDifferentials
