import PhaseTwo.DerivedCoverHopf

/-!
# The coefficient algebra of the covering group
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open scoped TensorProduct
open Algebra.TensorProduct
open CharTwo.Vertex.Family

variable {X : Type} [Group X]

/-- A dense abstract group carrying a prescribed family of root coefficients. -/
structure Realization (G : AffineGroup K A) (I X : Type) [Group X] where
  n : ℕ
  pos : 0 < n
  π : X →* G.Point K
  f : I → A
  norm : ∀ i, G.ε (f i) = 1
  c : I → X → K
  one : ∀ i, c i 1 = 1
  power : ∀ i x, c i x ^ n = (π x).eval (f i)
  factor : ∀ i y, ∃ a : A, G.ε a = c i y ∧
    ∀ x, c i (x*y) * (π x).eval (f i) = c i x * (π x).eval a
  frame : ∀ i, Frame (c i)

namespace Realization
variable (D : Realization G I X)

def basic (a : A) : X → K := fun x => (D.π x).eval a

def entry (i : I) (a b : X) : X → K := fun x => D.c i (a*x*b)

def generators : Set (X → K) :=
  Set.range D.basic ∪ {w | ∃ i a b, w = D.entry i a b ∨ w = invFun K X (D.entry i a b)}

def ring : Subalgebra K (X → K) := Algebra.adjoin K D.generators

theorem basic_mem (a : A) : D.basic a ∈ D.ring := Algebra.subset_adjoin (Or.inl ⟨a,rfl⟩)
theorem entry_mem (i : I) (a b : X) : D.entry i a b ∈ D.ring :=
  Algebra.subset_adjoin (Or.inr ⟨i,a,b,Or.inl rfl⟩)
theorem inv_mem (i : I) (a b : X) : invFun K X (D.entry i a b) ∈ D.ring :=
  Algebra.subset_adjoin (Or.inr ⟨i,a,b,Or.inr rfl⟩)

def pull : A →ₐ[K] D.ring :=
  (AlgHom.pi (fun x => (D.π x).eval)).codRestrict D.ring (D.basic_mem)

def e (i : I) (a b : X) : D.ring := ⟨D.entry i a b,D.entry_mem i a b⟩
def ei (i : I) (a b : X) : D.ring := ⟨invFun K X (D.entry i a b),D.inv_mem i a b⟩

theorem inv_stable : D.ring ≤ D.ring.comap (invFun K X) := by
  apply Algebra.adjoin_le
  rintro _ (⟨a,rfl⟩|⟨i,a,b,rfl|rfl⟩)
  · change invFun K X (D.basic a) ∈ D.ring
    have h : invFun K X (D.basic a) = D.basic (G.σ a) := by
      funext x
      change (D.π x⁻¹).eval a = (D.π x).eval (G.σ a)
      rw [map_inv,Point.inv_eval]
    exact h.symm ▸ D.basic_mem _
  · exact D.inv_mem i a b
  change invFun K X (invFun K X (D.entry i a b)) ∈ D.ring
  have h : invFun K X (invFun K X (D.entry i a b)) = D.entry i a b :=
    funext fun x => congrArg (D.entry i a b) (inv_inv x)
  exact h.symm ▸ D.entry_mem i a b

theorem basic_table (a : A) :
    table D.ring (Algebra.TensorProduct.map D.pull D.pull (G.Δ a)) = multFun K X (D.basic a) := by
  funext p
  obtain ⟨x,y⟩ := p
  change productMap (eval D.ring x) (eval D.ring y)
      (Algebra.TensorProduct.map D.pull D.pull (G.Δ a)) = (D.π (x*y)).eval a
  rw [map_mul,Point.mul_eval]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
  | tmul a b => rw [Algebra.TensorProduct.map_tmul,productMap_apply_tmul,productMap_apply_tmul]; rfl

theorem entry_table (i : I) (a b : X) :
    multFun K X (D.entry i a b) ∈ (table D.ring).range := by
  let F := D.frame i
  refine ⟨∑ s, ∑ t, F.e s t • (D.e i a (F.b s) ⊗ₜ[K] D.e i (F.a t) b),?_⟩
  funext p
  obtain ⟨x,y⟩ := p
  change productMap (eval D.ring x) (eval D.ring y) _ = D.c i (a*(x*y)*b)
  rw [← mul_assoc,mul_assoc (a*x),F.expand,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul,smul_eq_mul,productMap_apply_tmul]
  change F.e s t * (D.c i (a*x*F.b s) * D.c i (F.a t*y*b)) = _
  rw [mul_assoc (F.a t),mul_comm (D.c i (a*x*F.b s)),mul_assoc (F.e s t)]

theorem inv_table (i : I) (a b : X) :
    multFun K X (invFun K X (D.entry i a b)) ∈ (table D.ring).range := by
  let F := D.frame i
  refine ⟨∑ s, ∑ t, F.e s t • (D.ei i (F.a t) b ⊗ₜ[K] D.ei i a (F.b s)),?_⟩
  funext p
  obtain ⟨x,y⟩ := p
  change productMap (eval D.ring x) (eval D.ring y) _ = D.c i (a*(x*y)⁻¹*b)
  rw [mul_inv_rev,← mul_assoc,mul_assoc (a*y⁻¹),F.expand,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul,smul_eq_mul,productMap_apply_tmul]
  change F.e s t * (D.c i (F.a t*x⁻¹*b) * D.c i (a*y⁻¹*F.b s)) = _
  rw [mul_assoc (F.a t),mul_assoc (F.e s t)]

theorem hopf : Hopf D.ring where
  inv := D.inv_stable
  mul := by
    apply Algebra.adjoin_le
    rintro _ (⟨a,rfl⟩|⟨i,a,b,rfl|rfl⟩)
    · exact ⟨_,D.basic_table a⟩
    · exact D.entry_table i a b
    exact D.inv_table i a b

abbrev group : AffineGroup K D.ring := D.hopf.group
abbrev point : X →* D.group.Point K := D.hopf.point

def morph : D.group.Hom G := Hom.ofComul D.pull fun a => by
  apply product_ext
  intro x y
  exact (D.hopf.product_delta x y (D.pull a)).trans (congrFun (D.basic_table a) (x,y)).symm

theorem point_morph (x : X) : D.morph.point (D.point x) = D.π x := rfl

end Realization
end
end PhaseTwo.DerivedCover

