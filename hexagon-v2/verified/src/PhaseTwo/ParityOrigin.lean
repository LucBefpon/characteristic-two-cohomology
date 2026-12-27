import PhaseTwo.ParityFinite
import PhaseTwo.ParityInfinity

/-!
# The rational branch above zero has multiplicity one

The local ring at the origin is normal since its maximal ideal is
principal. Hence the integral closure of the parameter ring maps into it.
For any place above zero where the coordinates are regular, the local
ring at the origin is contained in the place. The kernel of evaluation
on the special fiber therefore vanishes at every such place.
-/
namespace PhaseTwo.Parity.Curve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {F A : Type} [Field F] [CommRing A] [IsDomain A] [Algebra F A] {a b : F}
    (c : Curve a b A) (L : Type) [Field L] [Algebra A L] [IsFractionRing A L]

omit [IsDomain A] in
theorem origin_prime : (RingHom.ker c.origin).IsPrime := RingHom.ker_isPrime _

attribute [local instance] origin_prime

abbrev atOrigin := Place L (RingHom.ker c.origin)

def localEval : c.atOrigin L →+* F :=
  IsLocalization.lift (g := c.origin.toRingHom)
    (fun x : (RingHom.ker c.origin).primeCompl => isUnit_iff_ne_zero.mpr x.property)

theorem localEval_map (x : A) :
    c.localEval L (algebraMap A (c.atOrigin L) x) = c.origin x :=
  IsLocalization.lift_eq _ _

theorem localEval_divides (x : c.atOrigin L) (h : c.localEval L x = 0) :
    algebraMap A (c.atOrigin L) c.t ∣ x := by
  let : IsLocalRing (c.atOrigin L) :=
    IsLocalization.AtPrime.isLocalRing _ (RingHom.ker c.origin)
  have hs : Function.Surjective (c.localEval L) := by
    intro r
    exact ⟨_,(c.localEval_map L (algebraMap F A r)).trans (c.origin.commutes r)⟩
  rw [← RingHom.mem_ker,IsLocalRing.ker_eq_maximalIdeal _ hs,
    maximal_principal L c.t (RingHom.ker c.origin) c.ker_origin,Ideal.mem_span_singleton] at h
  exact h

theorem integer_atOrigin [IsNoetherianRing A] (x : L) (hx : IsIntegral A x) :
    x ∈ c.atOrigin L := by
  let : IsIntegrallyClosed (c.atOrigin L) :=
    place_integrally_closed L c.t (RingHom.ker c.origin) c.ker_origin
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (hx.tower_top (A := c.atOrigin L))
  exact hy ▸ y.property

variable {B : Type} [CommRing B] [IsDomain B] [Algebra F B] [Algebra B L]
    [IsFractionRing B L] [Algebra F L] [IsScalarTower F A L] [IsScalarTower F B L]

theorem dominates (T : B) (ht : algebraMap A L c.t = algebraMap B L T)
    (P : Ideal B) [P.IsMaximal] (hP : T ∈ P)
    (hs : ∀ i, algebraMap A L (c.s i) ∈ Place L P) (x : L) (hx : x ∈ c.atOrigin L) :
    x ∈ Place L P := by
  let O := Place L P
  have hA : ∀ y, algebraMap A L y ∈ O := c.local_coordinates O
    (ht.symm ▸ O.algebraMap_mem T) hs
  let j : A → O := fun y => ⟨_,hA y⟩
  obtain ⟨n,d,hd,he⟩ := clear_place L (RingHom.ker c.origin) x hx
  have hu : IsUnit (j d) := by
    by_contra hn
    have hz := (residue_vanish L P (j d)).mp hn
    obtain ⟨u,hu⟩ := c.divisible d
    have h₁ : j d - algebraMap B O (algebraMap F B (c.origin d)) = algebraMap B O T * j u := by
      apply Subtype.ext
      change algebraMap A L d - algebraMap B L (algebraMap F B (c.origin d)) =
        algebraMap B L T * algebraMap A L u
      rw [← ht,← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply F A L,
        ← map_sub,hu,map_mul]
    have h₂ := congrArg (residue L P) h₁
    rw [map_sub,hz,residue_map,map_mul,residue_map,Ideal.Quotient.eq_zero_iff_mem.mpr hP,
      zero_mul,zero_sub,neg_eq_zero] at h₂
    let := Ideal.Quotient.field P
    exact hd ((map_eq_zero_iff (algebraMap F (B ⧸ P)) (algebraMap F (B ⧸ P)).injective).mp h₂)
  obtain ⟨z,hz⟩ := hu.exists_right_inv
  have hz' : algebraMap A L d * z.val = 1 := congrArg Subtype.val hz
  have h₃ : x = algebraMap A L n * z.val := by rw [← he,mul_assoc,hz',mul_one]
  rw [h₃]
  exact O.mul_mem (hA n) z.property

theorem evaluation [IsNoetherianRing A] (T : B) (ht : algebraMap A L c.t = algebraMap B L T)
    (hB : ∀ x : B, IsIntegral A (algebraMap B L x)) :
    ∃ f : B →ₐ[F] F, f T = 0 ∧
      ∀ (P : Ideal B) [P.IsMaximal], T ∈ P → (∀ i, algebraMap A L (c.s i) ∈ Place L P) →
        ∀ x : B, f x = 0 → ∃ d : B, d ∉ P ∧ T ∣ x * d := by
  let j : B →+* c.atOrigin L := (algebraMap B L).codRestrict (c.atOrigin L)
    (fun x => c.integer_atOrigin L _ (hB x))
  let f : B →ₐ[F] F := {
    (c.localEval L).comp j with
    commutes' := fun r => by
      have h : j (algebraMap F B r) = algebraMap A (c.atOrigin L) (algebraMap F A r) := by
        apply Subtype.ext
        exact (IsScalarTower.algebraMap_apply F B L r).symm.trans
          (IsScalarTower.algebraMap_apply F A L r)
      change c.localEval L (j (algebraMap F B r)) = _
      rw [h,localEval_map]
      exact c.origin.commutes r }
  refine ⟨f,?_,?_⟩
  · change c.localEval L (j T) = 0
    rw [show j T = algebraMap A (c.atOrigin L) c.t from Subtype.ext ht.symm,
      localEval_map,c.zero]
  intro P hP hm hs x hx
  obtain ⟨y,hy⟩ := c.localEval_divides L (j x) hx
  have hxy : algebraMap B L x = algebraMap A L c.t * y.val := congrArg Subtype.val hy
  have hreg := c.dominates L T ht P hm hs _ y.property
  obtain ⟨n,d,hd,he⟩ := clear_place L P y.val hreg
  refine ⟨d,hd,n,?_⟩
  apply IsFractionRing.injective B L
  rw [map_mul,map_mul,hxy,mul_assoc,he,ht]

end
end PhaseTwo.Parity.Curve
