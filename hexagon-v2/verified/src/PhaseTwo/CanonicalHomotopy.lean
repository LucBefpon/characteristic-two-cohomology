import PhaseTwo.CanonicalFinite

/-!
# Finite representatives modulo boundaries

Induction through the augmented resolution constructs a map on each
entire term. For cycles it gives a primitive modulo finite scalar
support. Linearity over R preserves the annihilation conditions used
to compute cohomology with support.
-/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} (h : Scalar.Extends K L e)

def rd (e : R →+* S) (n : ℕ) :
    let _ := under (L := L) e n
    let _ := under (L := L) e (n+1)
    I L S n →ₗ[R] I L S (n+1) :=
  let _ := under (L := L) e n
  let _ := under (L := L) e (n+1)
  { toFun := differential L S n
    map_add' x y := map_add (differential L S n) x y
    map_smul' a x := map_smul (differential L S n) (e a) x }

variable [CharP L 2]

omit [Algebra K L] [Algebra K R] in
theorem rd_exact (e : R →+* S) (n : ℕ) :
    let _ := under (L := L) e n
    let _ := under (L := L) e (n+1)
    let _ := under (L := L) e (n+2)
    (rd (L := L) e n).range = (rd (L := L) e (n+1)).ker := by
  let _ := under (L := L) e n
  let _ := under (L := L) e (n+1)
  let _ := under (L := L) e (n+2)
  apply Submodule.ext
  intro x
  exact SetLike.ext_iff.mp (Canonical.exact L S n) x

variable [IsNoetherianRing R]

theorem finite_homotopy (n : ℕ) :
    let _ := under (L := L) e n
    let _ := under (L := L) e (n+1)
    ∃ k : I L S (n+1) →ₗ[R] I L S n, ∀ z : I L S (n+1), differential L S (n+1) z = 0 →
      z - differential L S n (k z) ∈ finitePart h (n+1) := by
  induction n with
  | zero =>
    let _ := under (L := L) e 0
    let _ := under (L := L) e 1
    refine ⟨0,fun z hz => ?_⟩
    obtain ⟨x,rfl⟩ := (Canonical.exact L S 0).ge (show z ∈ (differential L S 1).ker from hz)
    rw [LinearMap.zero_apply,map_zero,sub_zero]
    exact finite_d h 0 x (finite_zero h x)
  | succ n ih =>
    let _ := under (L := L) e n
    let _ := under (L := L) e (n+1)
    let _ := under (L := L) e (n+2)
    let _ := under (L := L) e (n+3)
    obtain ⟨k,hk⟩ := ih
    exact advance (rd (L := L) e n) (rd e (n+1)) (rd e (n+2))
      (rd_exact e n) (rd_exact e (n+1)) (finitePart h (n+1)) (finitePart h (n+2))
      (finite_d h (n+1)) (finite_injective h n) (restricted_injective h n) k hk

end
end PhaseTwo.CanonicalField
