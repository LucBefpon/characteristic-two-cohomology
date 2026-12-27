import PhaseTwo.ManuscriptLatePfAltLocus

/-! # Proposition 12.1, alternating coordinates give precisely the reduction

Compare with ordinary matrix equations plus zero diagonal. In
particular the use of all larger principal Pfaffians creates no
extra constraint on that reduced rank locus.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {Y : Rect n R} {I H : Col n}
attribute [local instance] alt_domain alt_char
variable (K) [CharP K 2]
open CharTwo.AffineGroup.Representation
open Symplectic (value)

def rawAlternating (n r : ℕ) : Ideal (MatPoly (Letter n) K) :=
  Minors.rankIdeal K n r ⊔ Ideal.span (Set.range fun i => variableMatrix (Letter n) K i i)

omit [CharP K 2] in
theorem raw_test [Algebra K R] (p : MatPoly (Letter n) K →ₐ[K] R) :
    rawAlternating K n r ≤ RingHom.ker p ↔ Alternating (value p) ∧
    value p * sympJ R n * value p = 0 ∧ Cut r (value p) := by
  rw [rawAlternating,sup_le_iff,Minors.rank_test,Ideal.span_le]
  constructor
  · rintro ⟨⟨hs,hz,hr⟩,hd⟩
    exact ⟨⟨fun i j => congrArg (fun m => m j i) hs,fun i => hd ⟨i,rfl⟩⟩,hz,hr⟩
  rintro ⟨ha,hz,hr⟩
  refine ⟨⟨Matrix.ext fun i j => ha.symm j i,hz,hr⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact ha.diag i

def altMap (n r : ℕ) : MatPoly (Letter n) K →ₐ[K] AltRing K n r :=
  evalMatrix (alternating K n r)

theorem altMap_surjective (n r : ℕ) : Function.Surjective (altMap K n r) := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (rankIdeal K n r true) x
  let T := (altMap K n r).range
  change proj K n r true p ∈ T
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes]; exact T.algebraMap_mem _
  | add a b ha hb => rw [map_add]; exact T.add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul]
    apply T.mul_mem ha
    cases i with
    | vec i =>
      change proj K n r true (spGenV K n i) ∈ T
      rw [show proj K n r true (spGenV K n i) = 0 from congrFun (alt_v K n r) i]
      exact T.zero_mem
    | mat i j h =>
      refine ⟨MvPolynomial.X (i,j),?_⟩
      change evalMatrix (K := K) (alternating K n r) (MvPolynomial.X (i,j)) = _
      rw [evalMatrix_X,alternating,Matrix.map_apply,spGenP,Matrix.of_apply,dite_eq_left h]

theorem altMap_kernel (n r : ℕ) :
    RingHom.ker (altMap K n r).toRingHom = (rawAlternating K n r).radical := by
  have h : rawAlternating K n r ≤ RingHom.ker (altMap K n r) := by
    rw [raw_test,altMap,Symplectic.value,variableMatrix_eval]
    exact ⟨(alt_facts K n r).alt,(alt_facts K n r).mat,alternating_cut K n r⟩
  apply le_antisymm
  · let I := rawAlternating K n r
    let R := MatPoly (Letter n) K ⧸ I.radical
    let p := Ideal.Quotient.mkₐ K I.radical
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p a = 0
    rcases subsingleton_or_nontrivial R with ht|ht
    · exact Subsingleton.elim _ _
    let := CharTwo.reduced_quotient I
    let := charP_of_injective_algebraMap (algebraMap K R).injective 2
    obtain ⟨hs,hz,hr⟩ := (raw_test K p (r := r)).mp
      (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hx))
    have hl := (eval_test (K := K) hs 0 (r := r) (alt := true)).mpr (alt_cuts hs hz hr)
    let q := Ideal.Quotient.liftₐ _ (evaluation K (value p) 0) (fun _ hx => hl hx)
    have he : q.comp (altMap K n r) = p := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i,j⟩
      rw [AlgHom.comp_apply,altMap,evalMatrix_X]
      exact congrArg (fun m : Mat n R => m i j) (eval_p (K := K) hs 0)
    rw [← he,AlgHom.comp_apply,show altMap K n r a = 0 from ha,map_zero]
  rintro a ⟨j,hj⟩
  exact IsNilpotent.eq_zero (show IsNilpotent (altMap K n r a) from
    ⟨j,by rw [← map_pow]; exact h hj⟩)

end
end PhaseTwo.ManuscriptLate.Pf
