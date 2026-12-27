import SpinCliffordComponent
import SpinRankBridge

/-!
# The special component of the Clifford action over arbitrary test algebras
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {alt : Bool} {K R : Type} [Field K] [CommRing R] [Algebra K R]

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation

theorem idem_zero {b : R} (h : b^2 = b)
    (ht : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (u : R →ₐ[K] L), u b = 0) :
    b = 0 := by
  by_contra hb
  have hn : 1 - b ∈ nonunits R := by
    intro hu
    apply hb
    apply hu.mul_right_cancel
    rw [zero_mul,mul_sub,mul_one,← sq,h,sub_self]
  obtain ⟨m,hm,hm'⟩ := exists_max_ideal_of_mem_nonunits hn
  let := Ideal.Quotient.field m
  let L := AlgebraicClosure (R ⧸ m)
  let : Algebra K L := Algebra.compHom L (algebraMap K (R ⧸ m))
  let u : R →ₐ[K] L :=
    { ((algebraMap (R ⧸ m) L).comp (Ideal.Quotient.mk m)) with
      commutes' := fun _ => rfl }
  have he : u (1-b) = 0 := by
    change algebraMap (R ⧸ m) L (Ideal.Quotient.mk m (1-b)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm',map_zero]
  rw [map_sub,map_one,ht L u,sub_zero] at he
  exact one_ne_zero he

theorem eval_extend {L T : Type} [Field L] [Algebra K L] [CommRing T] [Algebra L T]
    [Algebra K T] [IsScalarTower K L T] (g : End n alt T) (p : Poly K n alt) :
    evalMatrix g (MvPolynomial.map (algebraMap K L) p) = evalMatrix g p := by
  have h := MvPolynomial.eval₂Hom_map_hom (algebraMap K L)
    (fun t : Index n alt × Index n alt => g t.1 t.2) (algebraMap L T) p
  rw [← IsScalarTower.algebraMap_eq K L T] at h
  exact h

variable [CharP K 2]

omit [CharP K 2] in
theorem change_base {L : Type} [Field L] [Algebra K L] {g : End n alt L}
    (hg : SO.Special g) : SpecialTest K g := by
  refine ⟨hg.1,fun p hp => ?_⟩
  rw [← eval_extend (L := L),← eval_extend (L := L) (1 : End n alt L)]
  apply hg.2
  intro T _ _ _ k hk
  let : Algebra K T := Algebra.compHom T (algebraMap K L)
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [eval_extend]
  exact hp T k hk

theorem field_test {P : Mat n R} {g : End n alt R} (a : Realizes P g)
    (he : alt = true → Commute (parity n R) P) {L : Type} [Field L] [Algebra K L]
    [IsAlgClosed L] (u : R →ₐ[K] L) : SpecialTest K (g.map u) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  apply change_base
  apply (a.map u.toRingHom).special
  intro ha
  rw [← parity_map n u.toRingHom]
  exact (he ha).map u.toRingHom.mapMatrix

variable [IsAlgClosed K]

theorem realizes_special {P : Mat n R} {g : End n alt R} (a : Realizes P g)
    (he : alt = true → Commute (parity n R) P) (hs : (special K n alt).Smooth)
    (hf : Full K n alt) : ∃ x : (special K n alt).Point R, toMatrix x = g := by
  rcases subsingleton_or_nontrivial R with h|h
  · exact ⟨1,Subsingleton.elim _ _⟩
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  let := finite K n alt
  obtain ⟨y,rfl⟩ := (matrix_range (K := K) g).mpr a.orthogonal
  obtain ⟨b,hb⟩ := clopen hs hf
  suffices InSubgroup (component (ambient K n alt)) y by
    obtain ⟨x,rfl⟩ := (Hull.points _ _).mpr this
    exact ⟨x,rfl⟩
  rw [hb.test]
  apply idem_zero (K := K) (by rw [← map_pow,hb.idem])
  intro L _ _ _ u
  have hm := hb.idem
  have hc := hb.counit
  change (Point.extend u y).eval b = 0
  have hh := field_test a he u
  rw [← matrix_extend] at hh
  obtain ⟨p,rfl⟩ := (Ideal.Quotient.mkₐ_surjective K (ideal K n alt)) b
  have hp := hh.2 p ((domains_iff p).mp (fun T _ _ _ z => by rw [← map_pow,hm]))
  rw [← map_one (matrix (K := K) (n := n) (alt := alt) (R := L)),
    ← quotient_eval,← quotient_eval,AlgHom.comp_apply,AlgHom.comp_apply,Point.one_eval,hc,map_zero] at hp
  exact hp

#print axioms realizes_special

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
