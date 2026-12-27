import CharTwo.BarNerveInfinitesimal
import CharTwo.VertexMatrixConeJets

/-!
# Independent square-zero parameters
Successively adjoining a dual number gives, in every length, test
parameters whose product detects every coefficient from the original
ring. This holds even over an arbitrary nonreduced coefficient ring.
-/
namespace CharTwo.AffineGroup.SquareParam
noncomputable section
open Polynomial Symbol.Jets Bar.Nerve
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def parameter (R : Type) [CommRing R] : SquareParam (Trunc R 2) :=
  ⟨DualTest.epsilon R, by rw [sq, DualTest.epsilon_square]⟩

def constants (K R : Type) [Field K] [CommRing R] [Algebra K R] :
    R →ₐ[K] Trunc R 2 :=
  (cut K 2).comp (IsScalarTower.toAlgHom K R R[X])

theorem read_parameter (K : Type) [Field K] [Algebra K R] (x : R) :
    DualTest.slope K R ((parameter R).val * constants K R x) = x := by
  change DualTest.slope K R (cut K 2 X * cut K 2 (C x)) = x
  rw [← map_mul, DualTest.slope_cut, coeff_X_mul _ 0, coeff_C_zero]

theorem parameter_injective (K R : Type) [Field K] [CommRing R] [Algebra K R] :
    Function.Injective (fun x : R => (parameter R).val * constants K R x) :=
  Function.LeftInverse.injective (g := DualTest.slope K R) (read_parameter K)

theorem prod_extend (r : R →ₐ[K] S) (t : List (SquareParam R)) :
    ((t.map (extend r)).map Subtype.val).prod = r ((t.map Subtype.val).prod) := by
  induction t with
  | nil => exact (map_one r).symm
  | cons x t ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih,
      map_mul]
    rfl

theorem independent (K R : Type) [Field K] [CommRing R] [Algebra K R] (n : ℕ) :
    ∃ (T : Coord K) (r : R →ₐ[K] T.carrier) (t : List (SquareParam T.carrier)),
      t.length = n ∧ Function.Injective (fun x : R => (t.map Subtype.val).prod * r x) := by
  induction n with
  | zero =>
    refine ⟨⟨R⟩, AlgHom.id K R, [], rfl, ?_⟩
    intro x y h
    change 1 * x = 1 * y at h
    simpa using h
  | succ n ih =>
    obtain ⟨T,r,t,ht,hi⟩ := ih
    let j := constants K T.carrier
    refine ⟨⟨Trunc T.carrier 2⟩, j.comp r, parameter _ :: t.map (extend j), by simp [ht], ?_⟩
    intro x y h
    apply hi
    apply parameter_injective K T.carrier
    change (parameter T.carrier).val * j _ = (parameter T.carrier).val * j _
    change ((parameter T.carrier :: t.map (extend j)).map Subtype.val).prod * j (r x) =
      ((parameter T.carrier :: t.map (extend j)).map Subtype.val).prod * j (r y) at h
    rw [List.map_cons, List.prod_cons, prod_extend, mul_assoc, mul_assoc, ← map_mul, ← map_mul] at h
    exact h

theorem detect (n : ℕ) {x y : R}
    (h : ∀ {S : Type} [CommRing S] [Algebra K S] (r : R →ₐ[K] S)
      (t : List (SquareParam S)), t.length = n →
        (t.map Subtype.val).prod * r x = (t.map Subtype.val).prod * r y) : x = y := by
  obtain ⟨S,r,t,ht,hi⟩ := independent K R n
  exact hi (h r t ht)

end
end CharTwo.AffineGroup.SquareParam
