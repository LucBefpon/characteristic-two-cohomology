import PhaseTwo.DerivedCoverLifts

/-!
# The abstract covering group and its distinguished scalar lifts
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

variable [IsDomain A] [IsIntegrallyClosed A] {P : Packet G I}

namespace Lift
variable (p q r : Lift P)

theorem assoc : p*q*r = p*(q*r) := by
  refine ext _ _ (by simp only [mul_g,mul_assoc]) ?_
  intro i
  apply mul_left_cancel₀ (Minor.right_ne p.g (P.nonzero i))
  apply mul_left_cancel₀ (Minor.right_ne (p*q).g (P.nonzero i))
  rw [mul_left_comm,mul_u,← mul_assoc,mul_u, mul_u, mul_g,
    rightPull_mul,AlgHom.comp_apply,mul_assoc (p.u i),← map_mul,← mul_u,
    AlgHom.comp_apply,mul_left_comm (G.rightPull p.g (G.rightPull q.g (P.f i))),map_mul]

theorem one_left : 1*p = p := by
  refine ext _ _ (by rw [mul_g,one_g,one_mul]) ?_
  intro i
  apply mul_left_cancel₀ (Minor.right_ne (1 : Lift P).g (P.nonzero i))
  rw [mul_u,one_g,one_u,rightPull_one,AlgHom.id_apply,AlgHom.id_apply]

theorem inv_left : p⁻¹ * p = 1 := by
  refine ext _ _ (by rw [mul_g,inv_g,inv_mul_cancel,one_g]) ?_
  intro i
  apply mul_left_cancel₀ (Minor.right_ne (p⁻¹).g (P.nonzero i))
  rw [mul_u,inv_g,one_u,mul_comm ((p⁻¹).u i),mul_comm _ (P.f i)]
  exact (inverse_exists p).choose_spec.2 i

instance instGroup : Group (Lift P) where
  mul_assoc p q r := assoc p q r
  one_mul p := one_left p
  mul_one p := by
    refine ext _ _ (by rw [mul_g,one_g,mul_one]) ?_
    intro i
    apply mul_left_cancel₀ (Minor.right_ne p.g (P.nonzero i))
    rw [mul_u,one_u,mul_comm]
  inv_mul_cancel p := inv_left p

def proj (P : Packet G I) : Lift P →* G.Point K where
  toFun p := p.g
  map_one' := rfl
  map_mul' p q := mul_g p q

theorem proj_surj (P : Packet G I) : Function.Surjective (proj P) := fun g => P.above g

variable {J : Type} [Group J] (π : J →* G.Point K) (χ : I → J →* Kˣ)
    (h : ∀ x i, G.rightPull (π x) (P.f i) = ((χ i x : K)^P.n) • P.f i)

def scalar (x : J) : Lift P where
  g := π x
  u := fun i => (χ i x : K) • P.f i
  power i := by
    rw [h,smul_mul_assoc,← pow_succ',Nat.sub_add_cancel P.pos,smul_pow]

def scalarMap : J →* Lift P where
  toFun := scalar π χ h
  map_one' := by
    apply ext
    · exact map_one π
    intro i
    change (χ i 1 : K) • P.f i = P.f i
    rw [map_one,Units.val_one,one_smul]
  map_mul' x y := by
    refine ext _ _ ?_ ?_
    · rw [mul_g]
      exact map_mul π x y
    intro i
    apply mul_left_cancel₀ (Minor.right_ne (scalar π χ h x).g (P.nonzero i))
    rw [mul_u]
    change G.rightPull (π x) (P.f i) * ((χ i (x*y) : K) • P.f i) =
      ((χ i x : K) • P.f i) * G.rightPull (π x) ((χ i y : K) • P.f i)
    rw [map_mul,Units.val_mul,map_smul,mul_smul,smul_mul_assoc,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_comm]

end Lift
end
end PhaseTwo.DerivedCover

