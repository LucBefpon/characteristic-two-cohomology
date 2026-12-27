import PhaseTwo.ResidualProductPowers

/-!
# Auxiliary squaring of the remaining torus coordinates
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

variable {B R R' : Type} [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [CommRing R'] [Algebra K R'] {N : AffineGroup K B} {U : N.Torus F.rank}
    {S : N.Torus s} {θ : N.Hom N} {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

variable {H : Subgroup (N.Point K)}

open _root_.PhaseTwo.Chart CharTwo.ExtensionA204.IntegrationDischarge
open MvPolynomial
variable {C D ι : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {p q : ℕ}

namespace OpenProduct

section
variable (K ι : Type) [Field K] (p q : ℕ) (C : Type) [CommRing C] [Algebra K C]

def squareB : OpenProduct ι p q C →ₐ[K] OpenProduct ι p q C :=
  specialize (base K ι p q C) (outer K ι p q C) (ta K ι p q C) ((tb K ι p q C)^2)

theorem squareB_base : (squareB K ι p q C).comp (base K ι p q C) = base K ι p q C :=
  specialize_base _ _ _ _

theorem squareB_outer (i : ι) : squareB K ι p q C (outer K ι p q C i) = outer K ι p q C i :=
  specialize_outer _ _ _ _ i

theorem squareB_ta (i : Fin p) :
    Units.map (squareB K ι p q C).toRingHom.toMonoidHom (ta K ι p q C i) = ta K ι p q C i :=
  congrFun (specialize_ta _ _ _ _) i

theorem squareB_tb (i : Fin q) :
    Units.map (squareB K ι p q C).toRingHom.toMonoidHom (tb K ι p q C i) =
      (tb K ι p q C i)^2 :=
  congrFun (specialize_tb _ _ _ _) i

variable [CharP K 2]

theorem second_embedding :
    (squareB K ι p q C).comp (embed K ι p q C) =
      (embed K ι p q C).comp (variablePower (AlgHom.id K C) secondPower) := by
  rw [squareB,specialize_embed,variablePower,comp_poly,poly_eq]
  refine ⟨rfl,funext ?_⟩
  rintro (i|i|i)
  · change outer K ι p q C i = embed K ι p q C ((X (Sum.inl i))^1)
    rw [pow_one]; rfl
  · change (ta K ι p q C i).val - 1 = embed K ι p q C ((X (Sum.inr (Sum.inl i)))^1)
    rw [ta_val,map_add,map_one,add_sub_cancel_left,pow_one]
  change ((tb K ι p q C i)^2).val - 1 = embed K ι p q C ((X (Sum.inr (Sum.inr i)))^2)
  rw [Units.val_pow_eq_pow_val,tb_val,map_add,map_one,AffineGroup.add_sq K,one_pow,
    add_sub_cancel_left,map_pow]

theorem squareB_inj [IsDomain C] : Function.Injective (squareB K ι p q C) := by
  apply inj_of_embed
  rw [second_embedding]
  exact (embed_inj (K := K) (ι := ι) (p := p) (q := q) (C := C)).comp
    (variablePower_inj (e := AlgHom.id K C) (fun _ _ h => h) power_product)

end

theorem square_units {v : Rˣ} {u : Dˣ} {φ : D →ₐ[K] R} [CharP K 2]
    (h : Units.map φ.toRingHom.toMonoidHom u = v^2) :
    v.val ∈ squarePreimage φ.range ∧ v⁻¹.val ∈ squarePreimage φ.range := by
  have hi : Units.map φ.toRingHom.toMonoidHom u⁻¹ = v⁻¹^2 := by rw [map_inv,h,inv_pow]
  exact ⟨⟨u.val,(congrArg Units.val h).trans (Units.val_pow_eq_pow_val _ _)⟩,
    ⟨u⁻¹.val,(congrArg Units.val hi).trans (Units.val_pow_eq_pow_val _ _)⟩⟩

theorem composite_squares (ι : Type) (p q : ℕ) [CharP K 2] {e : D →ₐ[K] C}
    (hs : Local.Squares e.toRingHom) :
    Local.Squares ((squareB K ι p q C).comp (invariantMap ι p q e)).toRingHom := by
  let φ := (squareB K ι p q C).comp (invariantMap ι p q e)
  have h : ∀ x, x ∈ squarePreimage φ.range := by
    refine generated _ ?_ ?_ ?_ ?_
    · intro y
      obtain ⟨z,hz⟩ := hs y
      change e z = y^2 at hz
      refine ⟨base K ι p q D z,?_⟩
      change (φ.comp (base K ι p q D)) z = _
      rw [show φ = _ from rfl,AlgHom.comp_assoc,invariantMap_base,← AlgHom.comp_assoc,
        squareB_base,AlgHom.comp_apply,hz,map_pow]
    · intro i
      refine ⟨outer K ι p q D i,?_⟩
      change φ (outer K ι p q D i) = _
      rw [show φ = _ from rfl,AlgHom.comp_apply,invariantMap_outer,map_pow,squareB_outer]
    · intro i
      refine square_units (u := ta K ι p q D i) ?_
      change Units.map (squareB K ι p q C).toRingHom.toMonoidHom
        (Units.map (invariantMap ι p q e).toRingHom.toMonoidHom (ta K ι p q D i)) = _
      rw [invariantMap_ta,map_pow,squareB_ta]
    intro i
    refine square_units (u := tb K ι p q D i) ?_
    change Units.map (squareB K ι p q C).toRingHom.toMonoidHom
      (Units.map (invariantMap ι p q e).toRingHom.toMonoidHom (tb K ι p q D i)) = _
    rw [invariantMap_tb,squareB_tb]
  exact h

end OpenProduct

end
end PhaseTwo.Residual

