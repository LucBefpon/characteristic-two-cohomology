import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Finsupp.Fintype

/-!
# Additive and multiplicative Tate classes of an involution

This reader uses actual module and ideal quotients. It does not assume
a group scheme, a Peter–Weyl filtration or a highest-weight theorem.
-/
namespace Frontier.Tate
set_option autoImplicit false
noncomputable section
open scoped TensorProduct

section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def fixed (s : V →ₗ[K] V) : Submodule K V := s.eqLocus LinearMap.id

/-- Additive norms among fixed vectors. Involutivity makes every norm fixed. -/
def boundaries (s : V →ₗ[K] V) : Submodule K (fixed s) :=
  (LinearMap.range (LinearMap.id + s)).comap (fixed s).subtype

abbrev H (s : V →ₗ[K] V) := ↥(fixed s) ⧸ boundaries s

def cls (s : V →ₗ[K] V) : fixed s →ₗ[K] H s := (boundaries s).mkQ

def induces (s : V →ₗ[K] V) (t : W →ₗ[K] W)
    (f : V →ₗ[K] W) (F : H s →ₗ[K] H t) : Prop :=
  ∀ x : fixed s, ∀ y : fixed t, f x.val = y.val → F (cls s x) = cls t y

end

/-- Short exactness after taking Tate classes, provided evaluation kills
norms on the middle space and detects classes on the lower space. -/
def evaluationStatement : Prop :=
  ∀ (K A B C E : Type) [Field K] [CharP K 2]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup E] [Module K E]
    (s : A →ₗ[K] A) (t : B →ₗ[K] B) (u : C →ₗ[K] C)
    (i : A →ₗ[K] B) (p : B →ₗ[K] C) (ev : B →ₗ[K] E),
    Function.Involutive s → Function.Involutive t → Function.Involutive u →
    Function.Injective i → Function.Surjective p → (∀ b, p b = 0 ↔ ∃ a, i a = b) →
    (∀ a, t (i a) = i (s a)) → (∀ b, u (p b) = p (t b)) →
    (∀ b, ev (b + t b) = 0) →
    (∀ a, s a = a → ev (i a) = 0 → ∃ x, x + s x = a) →
    ∃ (I : H s →ₗ[K] H t) (P : H t →ₗ[K] H u) (E' : H t →ₗ[K] E),
      induces s t i I ∧ induces t u p P ∧ (∀ b : fixed t, E' (cls t b) = ev b.val) ∧
      Function.Injective (E'.comp I) ∧ Function.Injective I ∧ Function.Surjective P ∧
      (∀ b, P b = 0 ↔ ∃ a, I a = b)

/-- An abstract form of the top-layer step. The representation-theoretic
inputs concern highest vectors, their images and the disjoint height bounds.
The conclusion detects all classes, including vectors below the top. -/
def detectionStatement : Prop :=
  ∀ (K A B C E : Type) [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup E] [Module K E]
    (I : A →ₗ[K] B) (P : B →ₗ[K] C) (ev : B →ₗ[K] E)
    (top : Submodule K B) (highest : B → Prop),
    (∀ b, P b = 0 ↔ ∃ a, I a = b) → Function.Injective (ev.comp I) →
    (∀ a, I a ∈ top → I a = 0) →
    (∀ b, b ≠ 0 → ev b = 0 → ∃ x, x ≠ 0 ∧ ev x = 0 ∧ highest x) →
    (∀ x, highest x → P x ≠ 0 → x ∈ top ∧
      ∃ y ∈ top, ev y ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧ P x = c • P y) →
    Function.Injective ev

/-- Exchanged summands have zero homology. -/
def pairedStatement : Prop :=
  ∀ (K A B : Type) [Field K] [CharP K 2]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (e : A ≃ₗ[K] B) (s : A × B →ₗ[K] A × B),
    (∀ a b, s (a,b) = (e.symm b, e a)) → Subsingleton (H s)

/-- Coordinatewise actions on products, including finite direct sums. -/
def productStatement : Prop :=
  ∀ (K ι : Type) [Field K] (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (s : ∀ i, V i →ₗ[K] V i) (t : (∀ i, V i) →ₗ[K] (∀ i, V i)),
    (∀ x i, t x i = s i (x i)) →
    ∃ F : H t ≃ₗ[K] (∀ i, H (s i)),
      ∀ x : fixed t, ∀ i, ∀ y : fixed (s i), x.val i = y.val →
        F (cls t x) i = cls (s i) y

def flip (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    V ⊗[K] V →ₗ[K] V ⊗[K] V := (TensorProduct.comm K V V).toLinearMap

/-- The diagonal coefficients identify the homology of the tensor flip.
The pure-square class is a natural Frobenius-semilinear map. -/
def tensorStatement : Prop :=
  ∀ (K V ι : Type) [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    [Fintype ι] (b : Module.Basis ι K V),
    ∃ (D : H (flip K V) ≃ₗ[K] (ι → K)) (Q : V → H (flip K V)),
      (∀ x : fixed (flip K V), ∀ i, D (cls (flip K V) x) i =
        (b.tensorProduct b).repr x.val (i,i)) ∧
      (∀ v, ∃ x : fixed (flip K V), x.val = v ⊗ₜ[K] v ∧ Q v = cls (flip K V) x) ∧
      (∀ v i, D (Q v) i = (b.repr v i)^2) ∧
      (∀ v w, Q (v + w) = Q v + Q w) ∧ (∀ c : K, ∀ v, Q (c • v) = c^2 • Q v) ∧
      Function.Injective Q ∧ ((∀ c : K, ∃ r : K, r^2 = c) → Function.Surjective Q) ∧
      (∀ g : V →ₗ[K] V, ∃ G : H (flip K V) →ₗ[K] H (flip K V),
        induces (flip K V) (flip K V) (TensorProduct.map g g) G ∧ ∀ v, G (Q v) = Q (g v))

def fixedRing {A : Type*} [CommRing A] (s : A →+* A) : Subring A :=
  s.eqLocus (RingHom.id A)

/-- The additive norms form the ideal of boundaries. The multiplicative
norm descends to a ring homomorphism whose value on fixed elements is
their square. A detecting evaluation after restriction gives both the
embedding into the restriction ring and the square inclusions. -/
def ringStatement : Prop :=
  ∀ (A : Type) [CommRing A] [CharP A 2] (s : A →+* A), Function.Involutive s →
    ∃ (I : Ideal (fixedRing s)) (N : A →+* (↥(fixedRing s) ⧸ I)),
      (∀ y : fixedRing s, y ∈ I ↔ ∃ a, a + s a = y.val) ∧
      (∀ a, ∃ y : fixedRing s, y.val = a * s a ∧ N a = Ideal.Quotient.mk I y) ∧
      (∀ y : fixedRing s, N y.val = (Ideal.Quotient.mk I y)^2) ∧
      ∀ (B C : Type) [CommRing B] [CommRing C] (r : A →+* B) (ev : B →+* C),
        Function.Surjective r → (∀ a, r (s a) = r a) →
        (∀ y : fixedRing s, ev (r y.val) = 0 → ∃ a, a + s a = y.val) →
        ∃ F : (↥(fixedRing s) ⧸ I) →+* B,
          (∀ y, F (Ideal.Quotient.mk I y) = r y.val) ∧
          Function.Injective (ev.comp F) ∧ Function.Injective F ∧
          (∀ a, F (N a) = (r a)^2) ∧ (∀ b : B, ∃ x, F x = b^2) ∧
          (IsReduced B → Function.Injective ev)

def statement : Prop :=
  evaluationStatement ∧ detectionStatement ∧ pairedStatement ∧ productStatement ∧
  tensorStatement ∧ ringStatement

end
end Frontier.Tate
