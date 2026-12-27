import PhaseTwo.MinorTranslate

/-!
# Lifts of translations by simultaneous roots of principal minors

A lift over g records the products fᵢ wᵢ in the coordinate ring,
where wᵢⁿ = (R_g fᵢ)/fᵢ in the function field. Multiplication uses
wᵢ(gh) = wᵢ(g) R_g wᵢ(h). Normality clears all denominators.
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

/-- A finite family of functions with a common translation exponent.
The finite-dimensional spaces are used later to form the coefficient algebra. -/
structure Packet (G : AffineGroup K A) (I : Type) where
  n : ℕ
  pos : 0 < n
  f : I → A
  norm : ∀ i, G.ε (f i) = 1
  roots : ∀ (g : G.Point K) i, ∃ r, G.rightPull g (f i) * f i^(n-1) = r^n
  space : I → Submodule K A
  finite : ∀ i, Module.Finite K (space i)
  contains : ∀ (g : G.Point K) i r, G.rightPull g (f i) * f i^(n-1) = r^n → r ∈ space i

structure Lift (P : Packet G I) where
  g : G.Point K
  u : I → A
  power : ∀ i, G.rightPull g (P.f i) * P.f i^(P.n-1) = u i ^ P.n

variable {P : Packet G I}

theorem Packet.nonzero (P : Packet G I) (i : I) : P.f i ≠ 0 := by
  intro h
  exact zero_ne_one ((map_zero G.ε).symm.trans ((congrArg G.ε h.symm).trans (P.norm i)))

theorem Packet.above (P : Packet G I) (g : G.Point K) : ∃ p : Lift P, p.g = g := by
  choose u hu using P.roots g
  exact ⟨⟨g,u,hu⟩,rfl⟩

namespace Lift
variable (p q r : Lift P)

@[ext] theorem ext (hg : p.g = q.g) (hu : ∀ i, p.u i = q.u i) : p = q := by
  cases p
  cases q
  simp only at hg hu
  cases hg
  cases funext hu
  rfl

theorem unit_power (P : Packet G I) (i : I) :
    G.rightPull 1 (P.f i) * P.f i^(P.n-1) = P.f i ^ P.n := by
  rw [rightPull_one,AlgHom.id_apply,← pow_succ',Nat.sub_add_cancel P.pos]

instance instOne : One (Lift P) := ⟨⟨1,P.f,unit_power P⟩⟩

@[simp] theorem one_g : (1 : Lift P).g = 1 := rfl
@[simp] theorem one_u : (1 : Lift P).u = P.f := rfl

variable [IsDomain A]

theorem ne (i : I) : p.u i ≠ 0 := by
  intro h
  have he := p.power i
  rw [h,zero_pow P.pos.ne'] at he
  exact mul_ne_zero (Minor.right_ne p.g (P.nonzero i)) (pow_ne_zero _ (P.nonzero i)) he

omit [IsDomain A] in
theorem prod_identity (i : I) :
    (p.u i * G.rightPull p.g (q.u i)) ^ P.n =
    (G.rightPull p.g (P.f i))^P.n *
      (G.rightPull (p.g*q.g) (P.f i) * P.f i^(P.n-1)) := by
  rw [mul_pow,← p.power,← map_pow,← q.power,map_mul,map_pow,
    ← AlgHom.comp_apply,← rightPull_mul]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel P.pos,pow_succ']
  ac_rfl

omit [IsDomain A] in
theorem inv_identity (i : I) :
    (P.f i * G.rightPull p.g⁻¹ (P.f i))^P.n =
    G.rightPull p.g⁻¹ (p.u i)^P.n *
      (G.rightPull p.g⁻¹ (P.f i) * P.f i^(P.n-1)) := by
  rw [mul_pow,← map_pow _ (p.u i),← p.power,map_mul,map_pow,
    ← AlgHom.comp_apply,← rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply]
  conv_lhs => lhs; rw [← Nat.sub_add_cancel P.pos,pow_succ']
  conv_lhs => rhs; rw [← Nat.sub_add_cancel P.pos,pow_succ']
  ac_rfl

variable [IsIntegrallyClosed A]

theorem divide {a b c : A} (ha : a ≠ 0) (e : b^P.n = a^P.n * c) :
    ∃ d : A, d^P.n = c ∧ a*d = b := by
  obtain ⟨d,hd⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff P.pos.ne').mp
    (show a^P.n ∣ b^P.n from ⟨c,e⟩)
  rw [hd,mul_pow] at e
  exact ⟨d,mul_left_cancel₀ (pow_ne_zero _ ha) e,hd.symm⟩

theorem product_exists : ∃ z : Lift P, z.g = p.g * q.g ∧
    ∀ i, G.rightPull p.g (P.f i) * z.u i = p.u i * G.rightPull p.g (q.u i) := by
  choose u hu hv using fun i => divide (P := P)
    (Minor.right_ne p.g (P.nonzero i)) (prod_identity p q i)
  exact ⟨⟨_,u,fun i => (hu i).symm⟩,rfl,hv⟩

theorem inverse_exists : ∃ z : Lift P, z.g = p.g⁻¹ ∧
    ∀ i, G.rightPull p.g⁻¹ (p.u i) * z.u i = P.f i * G.rightPull p.g⁻¹ (P.f i) := by
  choose u hu hv using fun i => divide (P := P)
    (Minor.right_ne p.g⁻¹ (p.ne i)) (inv_identity p i)
  exact ⟨⟨_,u,fun i => (hu i).symm⟩,rfl,hv⟩

instance instMul : Mul (Lift P) := ⟨fun p q => (product_exists p q).choose⟩
instance instInv : Inv (Lift P) := ⟨fun p => (inverse_exists p).choose⟩

@[simp] theorem mul_g : (p*q).g = p.g * q.g := (product_exists p q).choose_spec.1
@[simp] theorem inv_g : (p⁻¹).g = p.g⁻¹ := (inverse_exists p).choose_spec.1
theorem mul_u (i : I) :
    G.rightPull p.g (P.f i) * (p*q).u i = p.u i * G.rightPull p.g (q.u i) :=
  (product_exists p q).choose_spec.2 i

end Lift
end
end PhaseTwo.DerivedCover

