import LeviCheck.Propagation
import CharTwo.HeightProduct

/-!
# One prescribed leading coefficient in a rational representation

The equation is required for every translate, modulo weights strictly
below the specified height. This formulation also excludes all the
other weights of the same height, with no total order on characters.
-/
namespace LeviCheck
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data

noncomputable section
set_option autoImplicit false
variable {K A B M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
  {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
  {V : L.Representation M} {X : L.AlgebraAction B}

structure Leading (d : F.Data) (V : L.Representation M) (μ : F.P)
    (v : M) (r : A) (x : M) : Prop where
  weight : v ∈ d.weight V μ
  lower : ∀ g : L.Point K, (d.split V).Bound (d.height μ - 1)
    (V.onPoints g x - g⁻¹.eval r • v)

namespace Leading

variable {μ : F.P} {v x y : M} {r s : A}

theorem eq (h : Leading d V μ v r x) (g : L.Point K) {i : F.P}
    (hi : d.height μ ≤ d.height i) :
    (d.split V).proj i (V.onPoints g x) = g⁻¹.eval r • (d.split V).proj i v := by
  have e := h.lower g i (show d.height μ - 1 < d.height i by omega)
  rwa [map_sub, map_smul, sub_eq_zero] at e

theorem level (h : Leading d V μ v r x) : x ∈ d.W V (d.height μ) := by
  intro g i hi
  change d.height μ < d.height i at hi
  rw [h.eq g hi.le, (d.split V).proj_other (by rintro rfl; omega) h.weight, smul_zero]

theorem translate (h : Leading d V μ v r x) (k : L.Point K) :
    Leading d V μ v (L.regularL k r) (V.onPoints k x) := by
  refine ⟨h.weight, fun g => ?_⟩
  rw [← mul_apply_eq_comp, ← map_mul, ← L.regular_apply, L.regular_left,
    ← mul_inv_rev, L.regular_apply]
  exact h.lower (g*k)

theorem zero (hv : v ∈ d.weight V μ) : Leading d V μ v 0 0 := by
  refine ⟨hv, fun g i _ => ?_⟩
  rw [map_zero, map_zero, zero_smul, sub_zero, map_zero]

theorem add (h : Leading d V μ v r x) (h' : Leading d V μ v s y) :
    Leading d V μ v (r+s) (x+y) := by
  refine ⟨h.weight, fun g i hi => ?_⟩
  rw [map_add, map_add, add_smul, add_sub_add_comm,
    map_add, h.lower g i hi, h'.lower g i hi, add_zero]

theorem smul (c : K) (h : Leading d V μ v r x) : Leading d V μ v (c • r) (c • x) := by
  refine ⟨h.weight, fun g i hi => ?_⟩
  rw [map_smul, map_smul, smul_assoc, ← smul_sub, map_smul, h.lower g i hi, smul_zero]

/-- The leading coefficient of a highest vector is the normalized
principal minor. The opposite big cell detects the equality. -/
theorem of_highest (cell : BigCell d.weights) (con : d.ContractsBoth)
    (hv : d.weights.Highest V.onPoints μ v) (hr : F.Minor μ r) :
    Leading d V μ v r v := by
  refine ⟨hv.1, fun g i hi => ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  let e := f.comp ((d.split V).proj i)
  have hzero : V.inverseCoeff e v - e v • r = 0 := by
    apply cell.opposite_dense
    rintro u hu _ ⟨t, rfl⟩ w hw
    change (u⁻¹ * (F.T.τ t)⁻¹ * w⁻¹).eval _ = 0
    rw [map_sub, map_smul, V.inverseCoeff_ground, mul_inv_rev, mul_inv_rev, inv_inv,
      inv_inv, inv_inv, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
      hv.2 u hu, (d.eig_iff V).mp hv.1, map_smul, map_smul]
    have hlow := (con.rational V).2 w hw _ v hv.1 i (by
      change d.height μ ≤ d.height i
      change d.height μ - 1 < d.height i at hi
      omega)
    rw [map_sub, sub_eq_zero] at hlow
    have he : e (V.onPoints w v) = e v := congrArg f hlow
    rw [he, ← map_inv, hr.at_product (unipotents_inv hu) _ (unipotents_inv hw),
      Lattice.character_neg, Lattice.character_inv, inv_inv, smul_eq_mul, smul_eq_mul,
      mul_comm, sub_self]
  have e₀ := congrArg g⁻¹.eval hzero
  rw [map_sub, map_smul, V.inverseCoeff_ground, inv_inv, map_zero,
    smul_eq_mul, mul_comm] at e₀
  rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul]
  exact e₀

theorem mul {i j : F.P} {v w x y : B}
    (h : Leading d X.rep i v r x) (h' : Leading d X.rep j w s y) :
    Leading d X.rep (i+j) (v*w) (r*s) (x*y) := by
  refine ⟨d.weight_mul X h.weight h'.weight, fun g k hk => ?_⟩
  change d.height (i+j) - 1 < d.height k at hk
  rw [d.height_add] at hk
  have hl := d.bound_mul X (h.lower g) (h'.level g) k
    (show d.height i - 1 + d.height j < d.height k by omega)
  have hw : g⁻¹.eval r • v ∈ d.weight X.rep i := Submodule.smul_mem _ _ h.weight
  have hr := d.bound_mul X ((d.split X.rep).bound_single hw (le_refl _)) (h'.lower g) k
    (show d.height i + (d.height j - 1) < d.height k by omega)
  rw [X.act_rep, map_mul, ← X.act_rep, ← X.act_rep, map_mul, mul_smul,
    ← mul_smul_comm, ← smul_mul_assoc,
    show X.rep.onPoints g x * X.rep.onPoints g y - (g⁻¹.eval r • v) * (g⁻¹.eval s • w) =
      (X.rep.onPoints g x - g⁻¹.eval r • v) * X.rep.onPoints g y +
      (g⁻¹.eval r • v) * (X.rep.onPoints g y - g⁻¹.eval s • w) by ring,
    map_add, hl, hr, add_zero]

theorem one (d : F.Data) (X : L.AlgebraAction B) : Leading d X.rep 0 1 1 1 := by
  refine ⟨d.weight_one X, fun g i _ => ?_⟩
  rw [X.act_rep, map_one, map_one, one_smul, sub_self, map_zero]

end Leading
end
end LeviCheck
