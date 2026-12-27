import PhaseTwo.YonedaScalarExact
import PhaseTwo.YonedaScalarRestriction

/-! # Termwise base change of exact sequences and preservation of finite terms -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 290000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra L B]
    {F : A →+* B} {X Y : Obj A} {X' Y' : Obj B} {n : ℕ}
attribute [local instance] scalars tower
variable {Z : Obj A} {Z' : Obj B}
    {i : X.V →ₛₗ[F] X'.V} {j : Y.V →ₛₗ[F] Y'.V}
    {k : Z.V →ₛₗ[F] Z'.V}
variable (t : L ⊗[K] A ≃ₐ[L] B) (ht : ∀ a, t ((1 : L) ⊗ₜ[K] a) = F a)

include ht
theorem row_exists (hi : Extended K L F i) (hj : Extended K L F j)
    (s : Short X Y) : ∃ r : Short X' Y', Row K L F s r i j := by
  obtain ⟨W,k,hk⟩ := extended_exists t ht s.M
  obtain ⟨a,ha⟩ := extend_arrow t ht hi hk s.i
  obtain ⟨b,hb⟩ := extend_arrow t ht hk hj s.p
  let r : Short X' Y' := {
    M := W
    i := a
    p := b
    inj := arrow_injective hi hk ha s.inj
    surj := arrow_surjective hk hj hb s.surj
    exact := arrows_exact hi hk hj ha hb s.exact s.surj }
  exact ⟨r,k,hk,fun x => (ha x).symm,hb⟩

theorem sequence_exists (hi : Extended K L F i) (hj : Extended K L F j)
    (e : Seq X Y n) : ∃ r : Seq X' Y' n, Sequence K L F e r i j := by
  induction e generalizing X' Y' with
  | one s =>
    obtain ⟨r,hr⟩ := row_exists t ht hi hj s
    exact ⟨.one r,.one hr⟩
  | @cons X Z Y n s e ih =>
    obtain ⟨W,k,hk⟩ := extended_exists t ht Z
    obtain ⟨r,hr⟩ := row_exists t ht hi hk s
    obtain ⟨d,hd⟩ := ih hk hj
    exact ⟨.cons r d,.cons hr hk hd⟩

theorem diagram_exists {ε : A →ₐ[K] K} {θ : B →ₐ[L] L}
    {a : (unitObj ε).V →ₛₗ[F] (unitObj θ).V} (ha : Extended K L F a)
    (x : Extension ε n) : ∃ y : Extension θ n, Diagram K L a x y := by
  cases x with
  | zero f =>
    obtain ⟨g,hg⟩ := extend_arrow t ht ha ha f
    exact ⟨.zero g,hg⟩
  | positive e =>
    obtain ⟨r,hr⟩ := sequence_exists t ht ha ha e
    exact ⟨.positive r,hr⟩

omit ht
variable [Module.Finite K A]

theorem extended_finite (hi : Extended K L F i) (h : X.Finite) : X'.Finite := by
  obtain ⟨e,_⟩ := hi
  let : Module.Finite K X.V := (X.finite_iff (K := K)).mp h
  let : Module.Finite L X'.V := Module.Finite.equiv e
  exact Module.Finite.of_restrictScalars_finite L B X'.V

theorem sequence_finite {e : Seq X Y n} {d : Seq X' Y' n}
    (r : Sequence K L F e d i j) (h : e.FiniteTerms) : d.FiniteTerms := by
  induction r with
  | one t =>
    obtain ⟨_,hk,_⟩ := t
    exact extended_finite hk h
  | cons t _ _ ih =>
    obtain ⟨_,hk,_⟩ := t
    exact ⟨extended_finite hk h.1,ih h.2⟩

theorem diagram_finite {ε : A →ₐ[K] K} {θ : B →ₐ[L] L}
    {a : (unitObj ε).V →ₛₗ[F] (unitObj θ).V}
    {x : Extension ε n} {y : Extension θ n}
    (c : Diagram K L a x y) (h : x.FiniteTerms) : y.FiniteTerms := by
  cases x with
  | zero f => cases y; exact trivial
  | positive e =>
    cases y with
    | positive d =>
      change Sequence K L F e d a a at c
      exact sequence_finite c h

end
end PhaseTwo.YonedaScalar
