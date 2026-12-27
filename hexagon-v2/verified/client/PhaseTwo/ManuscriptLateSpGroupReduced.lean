import PhaseTwo.ManuscriptLateSpSmooth
import PhaseTwo.ManuscriptLateSymmetricDomain

/-! # Theorem 12.6, inversion on the affine symplectic group

Elimination of the form equations identifies the original fixed locus
with the unreduced matrix presentation.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Symplectic (groupIdeal value)
variable (K n)

theorem group_ideal :
    groupIdeal (sympJ K n) =
      Ideal.comap (quotient K n) (Inversion.equations (group K n).σ) := by
  let q := Ideal.Quotient.mkₐ K (groupIdeal (sympJ K n))
  apply le_antisymm
  · let p := Ideal.Quotient.mkₐ K (Inversion.equations (group K n).σ)
    let g : (group K n).Point (Coord K n ⧸ Inversion.equations (group K n).σ) := ⟨p⟩
    have hg : g^2 = 1 :=
      (raw_group_test g).mp (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hh := congrArg (points K n _) hg
    rw [map_pow,map_one,pow_two] at hh
    have hs : groupIdeal (sympJ K n) ≤ RingHom.ker (p.comp (quotient K n)) := by
      rw [Symplectic.group_test,Symplectic.standard_form]
      exact ⟨(points K n _ g).prop,congrArg Subtype.val hh⟩
    intro a ha
    rw [Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hs ha)
  · have hq : groupIdeal (sympJ K n) ≤ RingHom.ker q :=
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [Symplectic.group_test,Symplectic.standard_form] at hq
    let T := MatPoly (Letter n) K ⧸ groupIdeal (sympJ K n)
    let m : Mat n T := ⟨value q,hq.1⟩
    let y := (points K n T).symm m
    have he : points K n T y = m := (points K n T).apply_symm_apply _
    have hy : y^2 = 1 := by
      apply (points K n T).injective
      rw [map_pow,map_one,he,pow_two]
      exact Subtype.ext hq.2
    have hc : y.eval.comp (quotient K n) = q := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i,j⟩
      exact congrArg (fun x : Mat n T => x.val i j) he
    intro a ha
    have hz : y.eval.comp (quotient K n) a = 0 := (raw_group_test y).mpr hy ha
    rw [hc] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz

theorem group_reduced [CharP K 2] :
    IsReduced (Coord K n ⧸ Inversion.equations (group K n).σ) := by
  let := (Minors.standard_reduced K n).2
  constructor
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K n) z
  rintro ⟨m,hm⟩
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,← map_pow] at hm
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hh : Ideal.Quotient.mk (groupIdeal (sympJ K n)) a = 0 :=
    IsNilpotent.eq_zero ⟨m,by
      rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,group_ideal,Ideal.mem_comap]
      exact hm⟩
  rw [Ideal.Quotient.eq_zero_iff_mem,group_ideal,Ideal.mem_comap] at hh
  exact hh
end
end PhaseTwo.ManuscriptLate.Sp
