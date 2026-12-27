import PhaseTwo.ManuscriptLateSpReductive
import PhaseTwo.ManuscriptLatePfInvariants

/-! # Proposition 12.1, symmetric coordinates on the restricted nullcone

The actual symplectic tangent matrix is X. Multiply by J on the
right to obtain Z. The induced map on coordinate rings is an
isomorphism, and the two types of coordinates detect all test points.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Symplectic (value lieIdeal symmetricIdeal)
open Minors (RankRing proj)
open Pf (ordinary)
attribute [local instance] finite
variable [CharP K 2] [Algebra K R]

variable (K n)

def coneZ : M n (group K n).Cone :=
  tangent ((group K n).vector (group K n).polyD.restrict) * sympJ _ n

theorem coneZ_apply (p : (group K n).Cone →ₐ[K] R) :
    (coneZ K n).map p = tangent ((group K n).vector (p.comp (group K n).polyD.restrict)) *
      sympJ R n := by
  have h : (sympJ (group K n).Cone n).map p = sympJ R n := transport p.toRingHom n
  rw [coneZ,Matrix.map_mul,h]
  rfl

variable {K n}

theorem coneZ_ext {p q : (group K n).Cone →ₐ[K] R}
    (he : (coneZ K n).map p = (coneZ K n).map q) : p = q := by
  have h := congrArg (· * sympJ R n) he
  rw [coneZ_apply,coneZ_apply,mul_assoc,mul_assoc,square,mul_one,mul_one] at h
  let G := group K n
  have hh : p.comp G.polyD.restrict = q.comp G.polyD.restrict :=
    G.vector_injective (tangent_ext (G.vector_derives _) (G.vector_derives _) h)
  apply AlgHom.ext
  intro z
  obtain ⟨x,rfl⟩ := G.polyD.restrict_surjective z
  exact DFunLike.congr_fun hh x

omit [CharP K 2] in
theorem ordinary_ext {r : ℕ} {p q : RankRing K n r →ₐ[K] R}
    (h : (ordinary K n r).map p = (ordinary K n r).map q) : p = q :=
  Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun i => congrArg
    (fun m : M n R => m i.1 i.2) h)

variable (K n)

theorem coneZ_equations : Minors.rankIdeal K n n ≤ RingHom.ker (evalMatrix (K := K) (coneZ K n)) := by
  let G := group K n
  let q := G.polyD.restrict
  let X := tangent (G.vector q)
  have h : lieIdeal (sympJ K n) ≤ RingHom.ker (evalMatrix (K := K) X) :=
    (matrix_equations q).mp (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical ha))
  rw [Minors.redundant,← Symplectic.times_test _ (transpose K n) (square K n)]
  have he : (evalMatrix (K := K) (coneZ K n)).comp (Symplectic.timesForm (sympJ K n)) =
      evalMatrix (K := K) X := by
    rw [evalMatrix_unique ((evalMatrix (K := K) (coneZ K n)).comp _)]
    change evalMatrix (K := K) (value _) = _
    rw [Symplectic.value_times,value,variableMatrix_eval,Symplectic.standard_form,
      coneZ,mul_assoc,square,mul_one]
  rwa [he]

def coordinatesZ : RankRing K n n →ₐ[K] (group K n).Cone :=
  Ideal.Quotient.liftₐ _ (evalMatrix (coneZ K n)) (fun _ ha => coneZ_equations K n ha)

theorem coordinatesZ_map : (ordinary K n n).map (coordinatesZ K n) = coneZ K n :=
  Matrix.ext fun i j => evalMatrix_X (K := K) (coneZ K n) i j

theorem coordinatesZ_inverse : ∃ p : (group K n).Cone →ₐ[K] RankRing K n n,
    (coneZ K n).map p = ordinary K n n := by
  let := Minors.ordinary_domain K n n
  have hj : symmetricIdeal (sympJ K n) ≤ RingHom.ker (proj K n n) := by
    rw [← Minors.redundant]
    exact fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h := (Symplectic.times_test _ (transpose K n) (square K n) (proj K n n)).mpr hj
  obtain ⟨q,hq,he⟩ := matrix_lift _ h
  let p : (group K n).Cone →ₐ[K] RankRing K n n := Ideal.Quotient.liftₐ _ q (by
    rintro a ⟨m,hm⟩
    have h0 : q (a^m) = 0 := hq hm
    rw [map_pow] at h0
    exact IsNilpotent.eq_zero ⟨_,h0⟩)
  refine ⟨p,?_⟩
  rw [coneZ_apply]
  change tangent ((group K n).vector q) * sympJ _ n = _
  rw [he,Symplectic.value_times,Symplectic.standard_form,mul_assoc,square,mul_one]

def coneIso : RankRing K n n ≃ₐ[K] (group K n).Cone :=
  AlgEquiv.ofAlgHom (coordinatesZ K n) (coordinatesZ_inverse K n).choose
    (coneZ_ext (by
      change ((coneZ K n).map (coordinatesZ_inverse K n).choose).map (coordinatesZ K n) = coneZ K n
      rw [(coordinatesZ_inverse K n).choose_spec,coordinatesZ_map]))
    (ordinary_ext (by
      change ((ordinary K n n).map (coordinatesZ K n)).map (coordinatesZ_inverse K n).choose =
        ordinary K n n
      rw [coordinatesZ_map,(coordinatesZ_inverse K n).choose_spec]))

theorem coneIso_map : (ordinary K n n).map (coneIso K n) = coneZ K n := coordinatesZ_map K n

end
end PhaseTwo.ManuscriptLate.Sp
