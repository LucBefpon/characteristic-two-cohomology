import CharTwo.SymbolRootParameters
import CharTwo.SymbolCurve

/-!
# Orders along a contracting cocharacter

The contraction of a point is an actual polynomial arc centered at the
identity. Restriction to this arc bounds the order of any nonzero
weight vector of an induced space. The proof uses polynomial identities
at all nonzero scalars.
-/
namespace CharTwo.AffineGroup
open Symbol CharTwo.Lattice Polynomial
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

theorem poly_order_le {p : K[X]} {a : K} {n : ℕ} {m : ℤ} (ha : a ≠ 0)
    (hd : X^n ∣ p) (he : ∀ z : Kˣ, p.eval (z : K) = (↑(z ^ m) : K) * a) : (n : ℤ) ≤ m := by
  by_contra! hm
  obtain ⟨q,rfl⟩ := hd
  let r := ((n : ℤ) - m).toNat
  have hr : (r : ℤ) = (n : ℤ) - m := Int.toNat_of_nonneg (sub_nonneg.mpr hm.le)
  have e : X^r * q = C a := by
    apply poly_units_ext
    intro z
    apply mul_left_cancel₀ (z^m).ne_zero
    rw [eval_mul,eval_pow,eval_X,eval_C,← he,eval_mul,eval_pow,eval_X,← mul_assoc,
      ← Units.val_pow_eq_pow_val,← Units.val_mul,← zpow_natCast,hr,← zpow_add,
      add_sub_cancel,zpow_natCast,Units.val_pow_eq_pow_val]
  have hz := congrArg (eval (0 : K)) e
  rw [eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul,eval_C] at hz
  exact ha hz.symm

namespace Flag
variable {F : G.Flag} {η : F.Y} {g : G.Point K}

namespace Contracts
variable (h : F.Contracts η g)

/-- The polynomial orbit map including its value at zero. -/
def family : A →ₐ[K] K[X] where
  toFun a := (h a).choose
  map_one' := poly_units_ext fun z => by rw [(h _).choose_spec.2 z,map_one,eval_one]
  map_zero' := poly_units_ext fun z => by rw [(h _).choose_spec.2 z,map_zero,eval_zero]
  map_mul' a b := poly_units_ext fun z => by
    rw [eval_mul,(h _).choose_spec.2 z,(h a).choose_spec.2 z,(h b).choose_spec.2 z,map_mul]
  map_add' a b := poly_units_ext fun z => by
    rw [eval_add,(h _).choose_spec.2 z,(h a).choose_spec.2 z,(h b).choose_spec.2 z,map_add]
  commutes' c := poly_units_ext fun z => by
    rw [(h _).choose_spec.2 z,AlgHom.commutes,Algebra.algebraMap_self_apply,← C_eq_algebraMap,eval_C]

theorem family_zero (a : A) : (h.family a).eval 0 = G.ε a := (h a).choose_spec.1

theorem family_eval (a : A) (z : Kˣ) : (h.family a).eval (z : K) =
    (F.T.τ (cocharacter η z) * g * (F.T.τ (cocharacter η z))⁻¹).eval a :=
  (h a).choose_spec.2 z

theorem family_order {n : ℕ} {a : A} (ha : a ∈ G.m^n) : X^n ∣ h.family a := by
  refine adic_filtered (e := h.family.toRingHom) (m := G.m) ?_ n a ha
  intro b hb
  change (h.family b).coeff 0 = 0
  rw [coeff_zero_eq_eval_zero,h.family_zero,(G.mem_m _).mp hb]

end Contracts

namespace Data
variable (d : F.Data) {i j : F.P} {x : A}

/-- The actual preimage of the induced space in the coordinate algebra. -/
def inducedSpace (i : F.P) : Submodule K A :=
  (G.Induced d.weights i).comap G.regular.toLinearMap

theorem mem_inducedSpace :
    x ∈ d.inducedSpace i ↔ G.regular x ∈ G.Induced d.weights i := Iff.rfl

theorem inducedSpace_stable (i : F.P) : Weights.Stable G.regularL (d.inducedSpace i) := by
  intro g x hx
  apply d.mem_inducedSpace.mpr
  have h := (inducedAct d.weights i g ⟨G.regular x,d.mem_inducedSpace.mp hx⟩).property
  exact (show G.regular (G.regularL g x) = (inducedAct d.weights i g
    ⟨G.regular x,d.mem_inducedSpace.mp hx⟩).val from funext (G.regular_left x g)) ▸ h

theorem inducedSpace_torus (hx : x ∈ d.inducedSpace i) (z : TorusPoints K F.rank)
    (u : G.Point K) :
    G.regular x (u*(F.T.τ z)⁻¹) = (character i z : K) * G.regular x u := by
  have h := (d.mem_inducedSpace.mp hx).2.2 u (F.T.τ z) ⟨z,rfl⟩
  change _ = F.T.χ i _ * _ at h
  rwa [F.T.χ_apply] at h

theorem inducedSpace_value (hx : x ∈ d.inducedSpace i)
    (he : x ∈ d.weights.eig G.regularL j) (z : TorusPoints K F.rank) (u : G.Point K) :
    G.regular x (F.T.τ z*u*(F.T.τ z)⁻¹) = (character (i-j) z : K) * G.regular x u := by
  have hh := (d.weights.mem_eig _).mp he (F.T.τ z⁻¹) ⟨_,rfl⟩
  change _ = F.T.χ j _ • _ at hh
  rw [F.T.χ_apply] at hh
  rw [d.inducedSpace_torus hx,← inv_inv (F.T.τ z),
    ← G.regular_left,← map_inv,hh,map_smul,Pi.smul_apply,smul_eq_mul,← mul_assoc,
    sub_eq_add_neg,character_add,character_inv,character_neg,Units.val_mul]

theorem inducedSpace_order (hx : x ∈ d.inducedSpace i)
    (he : x ∈ d.weights.eig G.regularL j) {u : G.Point K} (hu : F.Contracts d.twiceRho u)
    (hn : G.regular x u ≠ 0) {n : ℕ} (ho : x ∈ G.m^n) :
    (n : ℤ) ≤ d.height i - d.height j := by
  have e : d.height i - d.height j = Lattice.pair (i-j) d.twiceRho := by
    simp only [height,Lattice.pair,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [e]
  apply poly_order_le hn (hu.family_order ho)
  intro z
  rw [hu.family_eval,← G.regular_apply,d.inducedSpace_value hx he,character_pair]

end Data
end Flag
end
end CharTwo.AffineGroup
