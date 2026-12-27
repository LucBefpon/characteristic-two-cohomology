import PhaseTwo.HeightLower
import PhaseTwo.HeightAction
import CharTwo.Main

/-!
# Intrinsic height filtration over any field of characteristic two

A single increasing filtration extends to the usual height filtration
over every algebraically closed overfield with every choice of flag.
The result applies to arbitrary algebra actions, without a finiteness
assumption on the algebra carrying the action.
-/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {X : G.AlgebraAction R}

def Realizes (X : G.AlgebraAction R) (J : Increasing K R) : Prop :=
  ∀ {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S} (h : Scalar.Extends K L e) {Y : (G.extendField L).AlgebraAction S},
    (∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) →
    ∀ [CharP L 2] [IsAlgClosed L] {F : (G.extendField L).Flag} (d : F.Data) (m : ℤ),
      extendSpace h (J.space m) = d.W Y.rep m

variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)
  {Y : (G.extendField L).AlgebraAction S} (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
  [CharP L 2] [IsAlgClosed L] {F : (G.extendField L).Flag} (d : F.Data)

variable [Algebra.FiniteType K A]

include he in
theorem realizes_stages [Normal K L] (red : G.Reductive) :
    Realizes X (stages h d Y) := by
  intro E U _ _ _ _ f k Z hf _ _ P u m
  let i : L →ₐ[K] E := IsAlgClosed.lift
  let : Algebra L E := i.toRingHom.toAlgebra
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  rw [← extend_tower h k,stages_scalar h he d red,geometric_change h k he hf d u red]

theorem increasing_ext {I J : Increasing K R} (h : ∀ m, I.space m = J.space m) : I = J := by
  cases I with
  | mk i _ _ =>
    cases J with
    | mk j _ _ =>
      cases i
      cases j
      cases funext h
      rfl

omit [Algebra.FiniteType K A] in
theorem Realizes.eq_stages {J : Increasing K R} (hJ : Realizes X J)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) (d : F.Data) : J = stages h d Y := by
  apply increasing_ext
  intro m
  exact (ground_extend h (J.space m)).symm.trans (congrArg (ground h) (hJ h he d m))

variable [CharP K 2]

theorem exists_unique (red : G.Reductive) (X : G.AlgebraAction R) :
    ∃! J : Increasing K R, Realizes X J := by
  let E := AlgebraicClosure K
  obtain ⟨P⟩ := flag_existence E _ (red.extendField E)
  obtain ⟨u⟩ := P.data_exists (red.extendField E)
  let k := Scalar.Extends.original K E R
  exact ⟨stages k u (action E X),realizes_stages k (action_scalar E X) u red,
    fun _ hJ => hJ.eq_stages k (action_scalar E X) u⟩

def height (red : G.Reductive) (X : G.AlgebraAction R) : Increasing K R :=
  (exists_unique red X).exists.choose

theorem height_spec (red : G.Reductive) (X : G.AlgebraAction R) :
    Realizes X (height red X) :=
  (exists_unique red X).exists.choose_spec

include he

theorem height_space (red : G.Reductive) (m : ℤ) :
    extendSpace h ((height red X).space m) = d.W Y.rep m :=
  height_spec red X h he d m

theorem mem_height (red : G.Reductive) (m : ℤ) (x : R) :
    x ∈ (height red X).space m ↔ e x ∈ d.W Y.rep m := by
  rw [← height_space h he d red]
  exact (mem_ground_extend h _ _).symm

omit he

theorem height_stable (red : G.Reductive) (X : G.AlgebraAction R) (m : ℤ) :
    ∀ v, ∀ x ∈ (height red X).space m, X.rep.action v x ∈ (height red X).space m := by
  let E := AlgebraicClosure K
  obtain ⟨P⟩ := flag_existence E _ (red.extendField E)
  obtain ⟨u⟩ := P.data_exists (red.extendField E)
  let k := Scalar.Extends.original K E R
  have hJ : Realizes X (height red X) := height_spec red X
  rw [hJ.eq_stages k (action_scalar E X) u]
  exact stages_stable k (action_scalar E X) u red m

end
end PhaseTwo.HeightField
