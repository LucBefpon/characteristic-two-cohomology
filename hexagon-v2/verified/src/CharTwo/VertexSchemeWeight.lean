import CharTwo.VertexInducedAction
import CharTwo.LocalPointGroup

/-!
# Eigenvectors for a reduced closed subgroup

Testing a weight on rational points, on the restricted coaction, or on
all test rings gives the same space. The coefficient may be any regular
function on the subgroup. In particular the fixed-vector criterion uses
the constant coefficient one.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B M S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} (H : Subgroup (G.Point K))

namespace Hull

theorem member_eval {g : G.Point K} (hg : g ∈ H) (a : A) :
    (member H hg).eval (π H a) = g.eval a := rfl

theorem member_onto (hc : G.Closed (H : Set (G.Point K))) (g : (scheme H).Point K) :
    ∃ (x : G.Point K) (hx : x ∈ H), member H hx = g := by
  let x := (incl H).point g
  have hx : x ∈ H := by
    rw [←rational H hc]
    exact ⟨g,rfl⟩
  exact ⟨x,hx,point_inj H (incl_member H hx)⟩

end Hull

namespace Representation

variable (V : G.Representation M)

def restrictCoefficients : M →ₗ[K] M ⊗[K] Hull.Coord H :=
  (TensorProduct.map LinearMap.id (Hull.π H).toLinearMap).comp V.coact

theorem restrict_eval (g : (Hull.scheme H).Point S) (x : M) :
    specialize g.eval.toLinearMap (restrictCoefficients H V x) =
      specialize ((Hull.incl H).point g).eval.toLinearMap (V.coact x) := by
  rw [restrictCoefficients,LinearMap.comp_apply]
  generalize V.coact x = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => simp only [map_add,ht,hr]
  | tmul m a => rfl

theorem restrict_ground {g : G.Point K} (hg : g ∈ H) (x : M) :
    Bar.FiniteGroup.slice (Hull.member H hg).eval.toLinearMap (restrictCoefficients H V x) =
      V.onPoints g x := by
  rw [restrictCoefficients,LinearMap.comp_apply]
  change _ = Bar.FiniteGroup.slice g.eval.toLinearMap (V.coact x)
  generalize V.coact x = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => simp only [map_add,ht,hr]
  | tmul m a => rw [TensorProduct.map_tmul,Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple]; rfl

theorem eigen_iff_ground (hc : G.Closed (H : Set (G.Point K))) (c : Hull.Coord H) (x : M) :
    restrictCoefficients H V x = x ⊗ₜ[K] c ↔
      ∀ (g : G.Point K) (hg : g ∈ H), V.onPoints g x = (Hull.member H hg).eval c • x := by
  constructor
  · intro h g hg
    rw [←restrict_ground H V hg x,h,Bar.FiniteGroup.slice_simple]
    rfl
  intro h
  apply (Hull.separating H).tensor
  intro g
  obtain ⟨g,hg,rfl⟩ := Hull.member_onto H hc g
  rw [restrict_ground,Bar.FiniteGroup.slice_simple,h g hg]
  rfl

theorem eigen_iff_test (c : Hull.Coord H) (x : M) :
    restrictCoefficients H V x = x ⊗ₜ[K] c ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (g : (Hull.scheme H).Point S),
        V.onTest S ((Hull.incl H).point g) (1 ⊗ₜ[K] x) = g.eval c ⊗ₜ[K] x := by
  constructor
  · intro h S _ _ g
    rw [onTest_tmul,one_smul,←restrict_eval,h,specialize_tmul]
    rfl
  intro h
  have e := h (Hull.Coord H) (Hull.scheme H).generic
  rw [onTest_tmul,one_smul,←restrict_eval] at e
  have ht (t : M ⊗[K] Hull.Coord H) :
      specialize (Hull.scheme H).generic.eval.toLinearMap t =
        TensorProduct.comm K M (Hull.Coord H) t := by
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => rw [map_add,ht,hr,map_add]
    | tmul m a => rfl
  rw [ht] at e
  exact (TensorProduct.comm K M (Hull.Coord H)).injective e

end Representation

namespace AlgebraAction

variable (X : G.AlgebraAction B)

theorem eigen_iff_test (c : Hull.Coord H) (b : B) :
    Representation.restrictCoefficients H X.rep b = b ⊗ₜ[K] c ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (p : B →ₐ[K] S) (g : (Hull.scheme H).Point S),
        X.point p ((Hull.incl H).point g) b = g.eval c * p b := by
  constructor
  · intro h S _ _ p g
    have e := X.testValue p ((Hull.incl H).point g) (1 ⊗ₜ[K] b)
    rw [(Representation.eigen_iff_test H X.rep c b).mp h S g,
      LinearMap.liftBaseChange_tmul,LinearMap.liftBaseChange_tmul,one_smul,smul_eq_mul] at e
    exact e.symm
  intro h
  let g : (Hull.scheme H).Point (B ⊗[K] Hull.Coord H) := ⟨includeRight⟩
  have e := h _ includeLeft g
  rw [X.point_def] at e
  refine Eq.trans ?_ (e.trans ?_)
  · change TensorProduct.map LinearMap.id (Hull.π H).toLinearMap (X.ρ b) = _
    generalize X.ρ b = t
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => rw [map_add,ht,hr,map_add]
    | tmul x a =>
      rw [TensorProduct.map_tmul,productMap_apply_tmul]
      change x ⊗ₜ[K] Hull.π H a = (x ⊗ₜ[K] (1 : Hull.Coord H)) * ((1 : B) ⊗ₜ[K] Hull.π H a)
      rw [tmul_mul_tmul,mul_one,one_mul]
  · change ((1 : B) ⊗ₜ[K] c) * (b ⊗ₜ[K] (1 : Hull.Coord H)) = _
    rw [tmul_mul_tmul,one_mul,mul_one]

theorem eigen_iff_points (hc : G.Closed (H : Set (G.Point K))) (c : Hull.Coord H) (b : B) :
    (∀ (g : G.Point K) (hg : g ∈ H), X.act g b = (Hull.member H hg).eval c • b) ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (p : B →ₐ[K] S) (g : (Hull.scheme H).Point S),
        X.point p ((Hull.incl H).point g) b = g.eval c * p b := by
  rw [←eigen_iff_test,Representation.eigen_iff_ground H X.rep hc]
  simp only [X.act_rep]

def subgroupFixed : Subalgebra K B where
  carrier := {b | ∀ (S : Type) [CommRing S] [Algebra K S] (p : B →ₐ[K] S)
    (g : (Hull.scheme H).Point S), X.point p ((Hull.incl H).point g) b = p b}
  algebraMap_mem' c _ _ _ p g := ((X.point p _).commutes c).trans (p.commutes c).symm
  zero_mem' _ _ _ p _ := (map_zero _).trans (map_zero p).symm
  one_mem' _ _ _ p _ := (map_one _).trans (map_one p).symm
  add_mem' {x y} hx hy S _ _ p g := by rw [map_add,hx S p g,hy S p g,map_add]
  mul_mem' {x y} hx hy S _ _ p g := by rw [map_mul,hx S p g,hy S p g,map_mul]

theorem subgroupFixed_iff (b : B) :
    b ∈ subgroupFixed H X ↔ Representation.restrictCoefficients H X.rep b =
      b ⊗ₜ[K] (1 : Hull.Coord H) := by
  rw [eigen_iff_test]
  simp only [map_one,one_mul]
  rfl

theorem subgroupFixed_points (hc : G.Closed (H : Set (G.Point K))) (b : B) :
    b ∈ subgroupFixed H X ↔ ∀ g ∈ H, X.act g b = b := by
  rw [subgroupFixed_iff,Representation.eigen_iff_ground H X.rep hc]
  simp only [X.act_rep,map_one,one_smul]

end AlgebraAction
end
end CharTwo.AffineGroup
