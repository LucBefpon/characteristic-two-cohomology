import CharTwo.VertexStageShift
import CharTwo.VertexDirectOrdinary

/-!
# Finite generation of Ext over R

The same comparison of cocycles used for regularity proves finite
generation by induction on the cohomological degree.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct
set_option autoImplicit false
variable {K R M : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] {U : IndexedAlgebra K R ℤ} {L : Internal U}
    (P : Presentation L M) {n : ℕ}

def initial (z : extCycles K R M 0) (i : P.index) :
    (differential K R 0).range :=
  ⟨z.val (P.vector i),by
    rw [Canonical.exact,LinearMap.mem_ker]
    exact (mem_extCycles _).mp z.property _⟩

def initialMap : extCycles K R M 0 →ₗ[R] P.index → (differential K R 0).range where
  toFun := initial P
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem initial_injective : Function.Injective (initialMap P) :=
  fun _ _ he => Subtype.ext (P.ext fun i => congrArg Subtype.val (congrFun he i))

theorem up_surjective (n : ℕ) : Function.Surjective (up P n) := by
  intro x
  obtain ⟨z,rfl⟩ := (extBoundaries K R M (n+1)).mkQ_surjective x
  obtain ⟨b,hb⟩ := lift_cycle P z
  exact ⟨⟨(z,b),hb⟩,rfl⟩

variable [IsNoetherianRing R]

include P in
theorem initial_finite : Module.Finite R (Ext K R M 0) := by
  let : Module.Finite R (I K R 0) := inferInstanceAs (Module.Finite R R)
  let : Module.Finite R (differential K R 0).range :=
    Module.Finite.of_surjective _ (differential K R 0).surjective_rangeRestrict
  let := Module.Finite.of_injective (initialMap P) (initial_injective P)
  exact Module.Finite.of_surjective _ (extBoundaries K R M 0).mkQ_surjective

omit [CharP K 2] in
theorem finite_image {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (u : A →ₗ[R] C) [Module.Finite R B]
    (hk : ∀ x, f x = 0 → u x = 0) (hu : Function.Surjective u) : Module.Finite R C := by
  let e := f.quotKerEquivRange
  let : Module.Finite R f.range := Module.Finite.of_fg (IsNoetherian.noetherian f.range)
  let := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let b := f.ker.liftQ u (fun t ht => hk t ht)
  apply Module.Finite.of_surjective b
  intro x
  obtain ⟨t,rfl⟩ := hu x
  exact ⟨f.ker.mkQ t,rfl⟩

theorem step_finite (n : ℕ) [Module.Finite R (Ext K R P.relations n)] :
    Module.Finite R (Ext K R M (n+1)) := by
  exact finite_image (R := R) (A := ↥(lifts P n)) (B := Ext K R P.relations n)
    (C := Ext K R M (n+1)) (down P n) (up P n) (shift (n := n) P) (up_surjective P n)

theorem ext_finite (L : Internal U) (n : ℕ) :
    ∀ {M : Type} [AddCommGroup M] [Module R M],
      Presentation L M → Module.Finite R (Ext K R M n) := by
  induction n with
  | zero =>
    intro M _ _ P
    exact initial_finite P
  | succ n ih =>
    intro M _ _ P
    obtain ⟨Q,_⟩ := P.next
    let := ih Q
    exact step_finite P n

end
end CharTwo.Canonical.Stage
