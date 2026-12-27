import PhaseTwo.YonedaScalarCoefficient

/-! # Scalar extension of actual Yoneda diagrams -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000

variable (K L : Type) [Field K] [Field L] [Algebra K L]
    {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra L B]
    (F : A →+* B) {X Y : Obj A} {X' Y' : Obj B}

/-- The distribution-compatible map identifies the new module with its
vector space scalar extension, including the specified inclusion. -/
def Extended (i : X.V →ₛₗ[F] X'.V) : Prop :=
  letI : Module K X.V := Module.compHom X.V (algebraMap K A)
  letI : Module L X'.V := Module.compHom X'.V (algebraMap L B)
  ∃ e : L ⊗[K] X.V ≃ₗ[L] X'.V, ∀ x : X.V, e ((1 : L) ⊗ₜ[K] x) = i x

def Row (s : Short X Y) (t : Short X' Y')
    (i : X.V →ₛₗ[F] X'.V) (j : Y.V →ₛₗ[F] Y'.V) : Prop :=
  ∃ k : s.M.V →ₛₗ[F] t.M.V, Extended K L F k ∧
    (∀ x, k (s.i x) = t.i (i x)) ∧ ∀ m, t.p (k m) = j (s.p m)

inductive Sequence : {X Y : Obj A} → {X' Y' : Obj B} → {n : ℕ} →
    Seq X Y n → Seq X' Y' n → (X.V →ₛₗ[F] X'.V) → (Y.V →ₛₗ[F] Y'.V) → Prop where
  | one {X Y : Obj A} {X' Y' : Obj B} {s : Short X Y} {t : Short X' Y'}
      {i : X.V →ₛₗ[F] X'.V} {j : Y.V →ₛₗ[F] Y'.V}
      (h : Row K L F s t i j) : Sequence (.one s) (.one t) i j
  | cons {X Z Y : Obj A} {X' Z' Y' : Obj B} {n : ℕ}
      {s : Short X Z} {t : Short X' Z'} {e : Seq Z Y n} {d : Seq Z' Y' n}
      {i : X.V →ₛₗ[F] X'.V} {k : Z.V →ₛₗ[F] Z'.V} {j : Y.V →ₛₗ[F] Y'.V}
      (h : Row K L F s t i k) (hk : Extended K L F k) (r : Sequence e d k j) :
        Sequence (.cons s e) (.cons t d) i j

end
end PhaseTwo.YonedaScalar

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_first finite_dist finiteAug

local notation "E" => G.extendField L
local notation "ε" => G.aug
local notation "θ" => AffineGroup.aug (G.extendField L)
local notation "F" => G.scalarDist L
local notation "κ" => G.barChange_semilinear L
local notation "B" => AffineGroup.Dist (G.extendField L)
variable {X Y Z : Obj G.Dist} {X' Y' Z' : Obj B} {n : ℕ}

def triv : (unitObj ε).V →ₛₗ[F] (unitObj θ).V where
  toFun x := algebraMap K L (val ε x)
  map_add' x y := map_add (algebraMap K L) (val ε x) (val ε y)
  map_smul' a x := by
    change algebraMap K L (ε a * val ε x) = θ (F a) * algebraMap K L (val ε x)
    rw [map_mul,G.scalarDist_aug]

def BaseChange : {q : ℕ} → Extension ε q → Extension θ q → Prop
  | _,.zero f,.zero g => ∀ x, g (triv G x) = triv G (f x)
  | _,.positive e,.positive d => Sequence K L F e d (triv G) (triv G)

end
end PhaseTwo.YonedaScalar
