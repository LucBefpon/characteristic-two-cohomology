import CharTwo.PointActions
import CharTwo.CupAction

/-!
# Inverse scalar twist and its rational action

On the underlying ring, the new scalar c acts by the old scalar c².
The point action is unchanged. If all coefficients of the old action
belong to the Frobenius image, an expansion in a vector-space basis
gives regular coefficients for the new action. Density and the coaction
laws then give a unique rational algebra action with these values.
-/
namespace CharTwo
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]

theorem mem_squares_iff [IsAlgClosed K] (a : A) :
    a ∈ squares K A ↔ ∃ b : A, b ^ 2 = a := by
  refine ⟨fun h => ?_, fun ⟨b, hb⟩ => hb ▸ sq_mem K b⟩
  change a ∈ Algebra.adjoin K _ at h
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ha
  | algebraMap k =>
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)
    exact ⟨algebraMap K A z, by rw [← map_pow, hz]⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a+b, AffineGroup.add_sq K _ _⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a*b, mul_pow _ _ _⟩

/-- The inverse scalar twist of a characteristic-two algebra. -/
def Untwist (_K B : Type) := B

namespace Untwist

instance : CommRing (Untwist K B) := inferInstanceAs (CommRing B)

instance : Algebra K (Untwist K B) :=
  RingHom.toAlgebra ((algebraMap K B).comp (frobenius K 2))

def of (K B : Type) [CommRing B] : B ≃+* Untwist K B := RingEquiv.refl B

def val (x : Untwist K B) : B := (of K B).symm x

omit [Field K] [CharP K 2] [Algebra K B] in
@[simp] theorem val_of (x : B) : val (of K B x) = x := rfl
omit [Field K] [CharP K 2] [Algebra K B] in
@[simp] theorem of_val (x : Untwist K B) : of K B (val x) = x := rfl

theorem val_smul (c : K) (x : Untwist K B) : val (c • x) = c^2 • val x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  rfl

theorem smul_of (c : K) (x : B) : c • of K B x = of K B (c^2 • x) :=
  congrArg (of K B) (val_smul c (of K B x))

theorem algebraMap_eq (c : K) :
    algebraMap K (Untwist K B) c = of K B (algebraMap K B (c^2)) := rfl

/-- A homogeneous subspace with the new scalar action. -/
def sub (V : Submodule K B) : Submodule K (Untwist K B) where
  carrier := {x | val x ∈ V}
  zero_mem' := V.zero_mem
  add_mem' hx hy := V.add_mem hx hy
  smul_mem' c x hx := by
    change val (c • x) ∈ V
    rw [val_smul]
    exact V.smul_mem _ hx

theorem mem_sub {V : Submodule K B} {x : Untwist K B} : x ∈ sub V ↔ val x ∈ V := Iff.rfl

def map (f : B →ₐ[K] B) : Untwist K B →ₐ[K] Untwist K B where
  __ := (of K B).toRingHom.comp (f.toRingHom.comp (of K B).symm.toRingHom)
  commutes' c := congrArg (of K B) (f.commutes (c^2))

@[simp] theorem map_apply (f : B →ₐ[K] B) (x : Untwist K B) :
    map f x = of K B (f (val x)) := rfl

end Untwist

namespace AffineGroup.AlgebraAction
variable {G : AffineGroup K A} (X : G.AlgebraAction B)

def untwistedPoints : G.Point K →* (Untwist K B →ₐ[K] Untwist K B) where
  toFun g := Untwist.map (X.act g)
  map_one' := by rw [act_one]; rfl
  map_mul' g h := by rw [act_mul]; rfl

variable [IsAlgClosed K]

theorem untwist_regular (hf : Representation.FactorsFrobenius X.rep) :
    Regular X.untwistedPoints := by
  intro x
  let e := Module.Basis.ofVectorSpace K B
  obtain ⟨S, hs⟩ := X.act_coordinates e (Untwist.val x)
  choose a ha using fun i => (mem_squares_iff (K := K) _).mp (hf (Untwist.val x) (e.coord i))
  refine ⟨∑ i ∈ S, Untwist.of K B (e i) ⊗ₜ[K] a i, fun g => ?_⟩
  change _ = Untwist.of K B (X.act g (Untwist.val x))
  rw [hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [specialize_simple, Untwist.smul_of, ← map_pow, ha i]

variable [Algebra.FiniteType K A] (s : G.Smooth) (hf : Representation.FactorsFrobenius X.rep)

/-- The untwist as an actual rational G-algebra. -/
def untwist (s : G.Smooth) (hf : Representation.FactorsFrobenius X.rep) :
    G.AlgebraAction (Untwist K B) :=
  (of_regular (G.separating_of_smooth s) X.untwistedPoints (X.untwist_regular hf)).choose

theorem untwist_act (g : G.Point K) (x : Untwist K B) :
    (X.untwist s hf).act g x = Untwist.of K B (X.act g (Untwist.val x)) :=
  DFunLike.congr_fun
    ((of_regular (G.separating_of_smooth s) X.untwistedPoints (X.untwist_regular hf)).choose_spec g) x

theorem untwist_weight (g : G.Point K) (x : B) (c : K) :
    (X.untwist s hf).act g (Untwist.of K B x) = c • Untwist.of K B x ↔
      X.act g x = c^2 • x := by
  rw [untwist_act, Untwist.val_of, Untwist.smul_of, (Untwist.of K B).injective.eq_iff]

end AffineGroup.AlgebraAction

namespace AffineGroup
variable [IsAlgClosed K] [Algebra.FiniteType K A] (G : AffineGroup K A)
def cupUntwist (s : G.Smooth) : G.AlgebraAction (Untwist K G.H) :=
  G.cupAction.untwist s (G.cup_factors s)
def tateUntwist (s : G.Smooth) : G.AlgebraAction (Untwist K G.T) :=
  G.tateAction.untwist s (G.tate_factors s)
end AffineGroup

end
end CharTwo
