import PhaseTwo.CanonicalRestricted

/-!
# The subcomplex of cochains with finite scalar support

A basis of the large field gives a direct sum of copies of each
ground-field coinduced term. It is injective over the ground algebra
by the Noetherian hypothesis. Its differential is componentwise.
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

abbrev under (e : R →+* S) (n : ℕ) : Module R (I L S n) := Module.compHom _ e

def includeAt (n : ℕ) (i : Scalar.Idx K L) :
    let _ := under (L := L) e n
    I K R n →ₗ[R] I L S n :=
  let _ := under (L := L) e n
  { toFun x := Scalar.basis K L i • up h n x
    map_add' x y := by rw [map_add,smul_add]
    map_smul' a x := by
      change _ = e a • Scalar.basis K L i • up h n x
      rw [(up h n).map_smulₛₗ,smul_algebra_smul_comm (Scalar.basis K L i) (e a)] }

def extractAt (n : ℕ) (i : Scalar.Idx K L) : Down (K := K) (L := L) e n :=
  down h ((Scalar.basis K L).coord i) n

theorem extract_include (n : ℕ) [DecidableEq (Scalar.Idx K L)]
    (i j : Scalar.Idx K L) (x : I K R n) :
    extractAt h n i (includeAt h n j x) = if i = j then x else 0 := by
  change down h _ n (Scalar.basis K L j • up h n x) = _
  rw [down_up,Module.Basis.coord_apply,Module.Basis.repr_self]
  by_cases hij : i = j
  · rw [ite_eq_left hij,hij,Finsupp.single_eq_same,one_smul]
  rw [ite_eq_right hij,Finsupp.single_eq_of_ne hij,zero_smul]

def finitePart (n : ℕ) :
    let _ := under (L := L) e n
    Submodule R (I L S n) :=
  let _ := under (L := L) e n
  small (includeAt h n)

theorem finite_iff {n : ℕ} {x : I L S n} : x ∈ finitePart h n ↔
    ∃ s : Finset (Scalar.Idx K L),
      ∑ i ∈ s, Scalar.basis K L i • up h n (down h ((Scalar.basis K L).coord i) n x) = x := by
  classical
  let _ := under (L := L) e n
  exact small_iff (includeAt h n) (extractAt h n) (extract_include h n)

theorem finite_zero (x : I L S 0) : x ∈ finitePart h 0 :=
  (finite_iff h).mpr (h.expand x)

theorem finite_d (n : ℕ) (x : I L S n) (hx : x ∈ finitePart h n) :
    differential L S n x ∈ finitePart h (n+1) := by
  obtain ⟨s,hs⟩ := (finite_iff h).mp hx
  apply (finite_iff h).mpr
  refine ⟨s,Eq.trans ?_ (congrArg (differential L S n) hs)⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [down_d,up_d]
  exact ((differential L S n).restrictScalars L).map_smul _ _ |>.symm

theorem finite_injective [IsNoetherianRing R] (n : ℕ) :
    let _ := under (L := L) e (n+1)
    IsInjectiveModule R (finitePart h (n+1)) := by
  classical
  let _ := under (L := L) e (n+1)
  change IsInjectiveModule R (small (includeAt h (n+1)))
  exact @finite_support_injective R _ (I K R (n+1)) (I L S (n+1)) (Scalar.Idx K L)
    _ _ _ _ (includeAt h (n+1)) (extractAt h (n+1)) _
    (extract_include h (n+1)) _ (@Canonical.injective K R _ _ _ n)

end
end PhaseTwo.CanonicalField
