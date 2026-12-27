import PhaseTwo.InvariantJetChart
import PhaseTwo.ResidualProduct

/-!
# Origin and parameter count on the invariant product
-/
namespace PhaseTwo.Residual.OpenProduct
noncomputable section
open CharTwo PhaseTwo.Multiplicity PhaseTwo.Chart MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {K A C D ι : Type} [Field K] [CommRing A] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K C] [Algebra K D] {p q m : ℕ}

section
variable (y : C →ₐ[K] K) (ι : Type) (p q : ℕ)

def origin : OpenProduct ι p q C →ₐ[K] K :=
  specialize y 0 1 1

theorem origin_embed :
    (origin y ι p q).comp (embed K ι p q C) =
      poly y (0 : ι ⊕ Fin p ⊕ Fin q → K) := by
  rw [origin,specialize_embed]
  apply congrArg (poly y)
  funext i
  rcases i with i | (i|i) <;> simp [coords]

theorem origin_jet : JetAt (embed K ι p q C) (origin y ι p q) := loc_jet _

theorem origin_base : (origin y ι p q).comp (base K ι p q C) = y :=
  specialize_base _ _ _ _

theorem origin_outer (i : ι) : origin y ι p q (outer K ι p q C i) = 0 :=
  specialize_outer _ _ _ _ _

theorem origin_ta (i : Fin p) : origin y ι p q (ta K ι p q C i).val = 1 :=
  congrArg Units.val (congrFun (specialize_ta y (0 : ι → K) (1 : Fin p → Kˣ)
    (1 : Fin q → Kˣ)) i)

theorem origin_tb (i : Fin q) : origin y ι p q (tb K ι p q C i).val = 1 :=
  congrArg Units.val (congrFun (specialize_tb y (0 : ι → K) (1 : Fin p → Kˣ)
    (1 : Fin q → Kˣ)) i)

theorem origin_atUnit : y.comp (atUnit K ι p q C) = origin y ι p q := by
  apply loc_ext
  rw [AlgHom.comp_assoc,atUnit,specialize_embed,comp_poly,origin_embed]
  apply congrArg (poly y)
  funext i
  rcases i with i | (i|i) <;> simp [coords]

theorem origin_invariantMap (e : D →ₐ[K] C) :
    (origin y ι p q).comp (invariantMap ι p q e) = origin (y.comp e) ι p q := by
  apply ext
  · rw [AlgHom.comp_assoc,invariantMap_base,← AlgHom.comp_assoc,origin_base,origin_base]
  · intro i
    rw [AlgHom.comp_apply,invariantMap_outer,map_pow,origin_outer,origin_outer,
      zero_pow (by decide : 2 ≠ 0)]
  · intro i
    have he : invariantMap ι p q e (ta K ι p q D i).val = (ta K ι p q C i).val^2 :=
      (congrArg Units.val (invariantMap_ta ι p q e i)).trans (Units.val_pow_eq_pow_val _ _)
    rw [AlgHom.comp_apply,he,map_pow,origin_ta,one_pow,origin_ta]
  intro i
  have he : invariantMap ι p q e (tb K ι p q D i).val = (tb K ι p q C i).val :=
    congrArg Units.val (invariantMap_tb ι p q e i)
  rw [AlgHom.comp_apply,he,origin_tb,origin_tb]

end

theorem count_model [Fintype ι] {x : A →ₐ[K] K} {y : C →ₐ[K] K}
    (h : ModelAt x (origin y ι p q)) (hc : Fintype.card ι + p + q = m) :
    ModelAt x (Multiplicity.origin y m) := by
  have h' : ModelAt x (poly y (0 : ι ⊕ Fin p ⊕ Fin q → K)) := by
    rw [← origin_embed]
    exact h.unlocalize
  have hm : Fintype.card (ι ⊕ Fin p ⊕ Fin q) = m := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      ← Nat.add_assoc,hc]
  let e := Fintype.equivFinOfCardEq hm
  apply h'.source_equiv ((MvPolynomial.renameEquiv C e).restrictScalars K)
  apply poly_ext
  · intro b
    change Multiplicity.origin y m (MvPolynomial.renameEquiv C e (MvPolynomial.C b)) =
      poly y (0 : ι ⊕ Fin p ⊕ Fin q → K) (MvPolynomial.C b)
    rw [MvPolynomial.renameEquiv_apply,MvPolynomial.rename_C,Multiplicity.origin_C,poly_C]
  intro i
  change Multiplicity.origin y m (MvPolynomial.renameEquiv C e (X i)) =
    poly y (0 : ι ⊕ Fin p ⊕ Fin q → K) (X i)
  rw [MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,Multiplicity.origin_X,poly_X,Pi.zero_apply]

end
end PhaseTwo.Residual.OpenProduct
