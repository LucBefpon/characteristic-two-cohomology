import CharTwo.ExampleGL2Cohomology
import CharTwo.SymbolPGLOrder
import CharTwo.LocalPolynomialDimension
import CharTwo.LocalUniversal

/-!
# The involution locus I_{GL₂} and Tate ring T_{GL₂}

Proves that every reduced involution in `GL₂` has determinant `1` so
`(GL2.group K).Involutions ≃ₐ[K] (SL2.group K).Involutions`, deduces
injectivity of `(toSL K).pullT`, proves `(toPGL K).pullT` is a filtered
algebra isomorphism `(PGL2.group K).T ≃ₐ[K] (GL2.group K).T`, and computes
the Krull dimensions of `T_{GL₂}` and `FirstExt_{GL₂}` over every
characteristic-two field `K`.
-/
namespace CharTwo.GL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial Symbol Local
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type
attribute [local instance] PGL2.finite_type

abbrev invRes := Inversion.restrict (group K).σ

theorem involution_det_eq_one : invRes K (det K) = 1 := by
  let := Inversion.locus_reduced (group K).σ
  have hinv : invRes K (detInv K) = invRes K (det K) := by
    rw [← σ_det K]
    exact Inversion.restrict_apply (group K).σ (det K)
  have hsq : invRes K (det K) ^ 2 = 1 := by
    calc
      invRes K (det K) ^ 2 = invRes K (detInv K) * invRes K (det K) := by rw [pow_two, hinv]
      _ = invRes K (detInv K * det K) := (map_mul _ _ _).symm
      _ = 1 := by rw [detInv_mul_det_coord, map_one]
  have hnil : (invRes K (det K) - 1) ^ 2 = 0 := by
    calc
      (invRes K (det K) - 1) ^ 2
          = (invRes K (det K) ^ 2 + 1 ^ 2) - (invRes K (det K) + invRes K (det K)) := by ring
      _ = (1 + 1) - 0 := by rw [hsq, one_pow, twice K (invRes K (det K))]
      _ = 0 := by rw [twice K (1 : (group K).Involutions), sub_zero]
  exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨2, hnil⟩)

theorem involution_detInv_eq_one : invRes K (detInv K) = 1 := by
  rw [← σ_det K, Inversion.restrict_apply, involution_det_eq_one]

private def slCoordToInv : SL2.Coord K →ₐ[K] (group K).Involutions :=
  SL2.evaluate K (SL2.matrix (invRes K (a K)) (invRes K (b K)) (invRes K (c K)) (invRes K (e K))
    (by
      rw [← map_mul, ← map_mul, ← map_sub]
      exact involution_det_eq_one K))

private theorem slCoordToInv_entry (i j : Fin 2) :
    slCoordToInv K (SL2.entry K i j) = invRes K (entry K i j) := by
  rw [slCoordToInv, SL2.eval_entry]
  fin_cases i <;> fin_cases j <;> rfl

private theorem slCoordToInv_sigma (z : SL2.Coord K) :
    slCoordToInv K ((SL2.group K).σ z) = slCoordToInv K z := by
  have h : (slCoordToInv K).comp (SL2.group K).σ = slCoordToInv K := by
    apply SL2.hom_ext K
    intro i j
    rw [AlgHom.comp_apply, slCoordToInv_entry]
    fin_cases i <;> fin_cases j
    · change slCoordToInv K ((SL2.group K).σ (SL2.a K)) = invRes K (a K)
      rw [SL2.σ_a, slCoordToInv_entry, ← one_mul (invRes K (e K)), ← involution_detInv_eq_one K,
        ← map_mul, ← (σ_entries K).1]
      exact Inversion.restrict_apply (group K).σ (a K)
    · change slCoordToInv K ((SL2.group K).σ (SL2.b K)) = invRes K (b K)
      rw [SL2.σ_b, slCoordToInv_entry]
    · change slCoordToInv K ((SL2.group K).σ (SL2.c K)) = invRes K (c K)
      rw [SL2.σ_c, slCoordToInv_entry]
    · change slCoordToInv K ((SL2.group K).σ (SL2.e K)) = invRes K (e K)
      rw [SL2.σ_e, slCoordToInv_entry, ← one_mul (invRes K (a K)), ← involution_detInv_eq_one K,
        ← map_mul, ← (σ_entries K).2.2.2]
      exact Inversion.restrict_apply (group K).σ (e K)
  exact DFunLike.congr_fun h z

def involutionFromSL : (SL2.group K).Involutions →ₐ[K] (group K).Involutions :=
  Ideal.Quotient.liftₐ _ (slCoordToInv K) (by
    let := Inversion.locus_reduced (group K).σ
    apply radical_le_ker _ _ inferInstance
    apply Ideal.span_le.mpr
    rintro _ ⟨z, rfl⟩
    change slCoordToInv K (z - (SL2.group K).σ z) = 0
    rw [map_sub, slCoordToInv_sigma, sub_self])

def involutionToSL : (group K).Involutions ≃ₐ[K] (SL2.group K).Involutions :=
  AlgEquiv.ofAlgHom (toSL K).pullI (involutionFromSL K) (by
    apply AlgHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Inversion.restrict_surjective _ z
    have hcomp : ((toSL K).pullI.comp (slCoordToInv K)) = Inversion.restrict (SL2.group K).σ := by
      apply SL2.hom_ext K
      intro i j
      rw [AlgHom.comp_apply, slCoordToInv_entry]
      change Inversion.restrict (SL2.group K).σ ((toSL K).pull (entry K i j)) = _
      rw [toSL_pull_entry]
    exact DFunLike.congr_fun hcomp x) (by
    apply AlgHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Inversion.restrict_surjective _ z
    have hcomp : ((involutionFromSL K).comp ((toSL K).pullI.comp (invRes K))) = invRes K := by
      apply hom_ext K
      · intro i j
        change involutionFromSL K (Inversion.restrict (SL2.group K).σ ((toSL K).pull (entry K i j))) = _
        rw [toSL_pull_entry]
        exact slCoordToInv_entry K i j
      · change involutionFromSL K (Inversion.restrict (SL2.group K).σ ((toSL K).pull (detInv K))) = _
        have hdet : (toSL K).pull (detInv K) = 1 := by
          have h := congrArg (fun M : Mat (SL2.Coord K) => detInvVal M)
            (toSL_point K (SL2.group K).generic)
          rw [points_detInv] at h
          have hd : Matrix.GeneralLinearGroup.det
              (Matrix.SpecialLinearGroup.toGL
                ((SL2.points K (SL2.Coord K)) (SL2.group K).generic)) = 1 :=
            Units.ext ((SL2.points K (SL2.Coord K)) (SL2.group K).generic).prop
          rw [detInvVal, hd, inv_one, Units.val_one] at h
          exact h
        rw [hdet, map_one, map_one, involution_detInv_eq_one]
    exact DFunLike.congr_fun hcomp x)

theorem involutionToSL_apply (x : (group K).Involutions) :
    involutionToSL K x = (toSL K).pullI x := rfl

theorem toSL_pullT_injective : Function.Injective (toSL K).pullT := by
  intro x y h
  apply (maps K).tate.injective
  apply Subtype.ext
  apply (involutionToSL K).injective
  change (toSL K).pullI ((maps K).tate x).val = (toSL K).pullI ((maps K).tate y).val
  have hx := congrArg Subtype.val ((natural_toSL K).squares.tate x)
  have hy := congrArg Subtype.val ((natural_toSL K).squares.tate y)
  exact hx.symm.trans ((congrArg (fun w => ((SL2.reductive K).maps.tate w).val) h).trans hy)

theorem toSL_pullT_comp_toPGL (z : (PGL2.group K).T) :
    (toSL K).pullT ((toPGL K).pullT z) = (PGL2.projection K).pullT z := by
  have h1 := DFunLike.congr_fun (AffineGroup.Hom.pullT_comp (toPGL K) (toSL K)) z
  have h2 := congrArg (fun f : (SL2.group K).Hom (PGL2.group K) => f.pullT z) (toPGL_comp_toSL K)
  exact h1.symm.trans h2

theorem pullT_toPGL_injective : Function.Injective (toPGL K).pullT := by
  intro x y h
  apply PGL2.pullT_injective K
  rw [← toSL_pullT_comp_toPGL, ← toSL_pullT_comp_toPGL, h]

private theorem approximate_tate (z : (group K).T) (n : ℕ) :
    ∃ y : (PGL2.group K).T,
      z - (toPGL K).pullT y ∈ (group K).F n ∧
      ∀ k, n ≤ k → homogeneousComponent k (PGL2.tate K y).val = 0 := by
  induction n with
  | zero =>
    refine ⟨0, ?_, fun k _ => by rw [map_zero]; exact map_zero _⟩
    rw [map_zero, sub_zero]
    exact mem_zero _ _
  | succ n ih =>
    obtain ⟨y, hw, hydeg⟩ := ih
    let w : (group K).T := z - (toPGL K).pullT y
    have htw : Symbol.term (group K).F n w hw ∈ Symbol.grade K (group K).F n :=
      (mem_grade K (group K).F).mpr ⟨w, hw, rfl⟩
    let q : PGL2.E K := graded K (Symbol.term (group K).F n w hw)
    have hq_hom : q.val.IsHomogeneous n := (graded_degree K n _).mp htw
    let v : (PGL2.group K).T := (PGL2.tate K).symm q
    have hv : v ∈ (PGL2.group K).F n := by
      rw [PGL2.order K n v, AlgEquiv.apply_symm_apply]
      rw [mem_origin_pow_iff]
      intro i hi
      rw [homogeneousComponent_of_mem hq_hom, ite_eq_right (by omega)]
    have hv_term : (toPGL K).pullGrT (Symbol.term (PGL2.group K).F n v hv) =
        Symbol.term (group K).F n w hw := by
      apply (graded K).injective
      rw [graded_pullGrT]
      apply Subtype.ext
      rw [PGL2.leading K hv, AlgEquiv.apply_symm_apply, hom_component_self hq_hom]
    have hdiff : w - (toPGL K).pullT v ∈ (group K).F (n + 1) := by
      have hwv : w - (toPGL K).pullT v ∈ (group K).F n :=
        sub_mem hw ((toPGL K).pullT_mem hv)
      apply (term_eq_zero_iff (group K).F hwv).mp
      have hadd : Symbol.term (group K).F n (w - (toPGL K).pullT v) hwv +
          Symbol.term (group K).F n ((toPGL K).pullT v) ((toPGL K).pullT_mem hv) =
          Symbol.term (group K).F n w hw :=
        (term_add (group K).F hwv ((toPGL K).pullT_mem hv)).trans
          (term_congr (group K).F (sub_add_cancel w ((toPGL K).pullT v)))
      have hsub : Symbol.term (group K).F n (w - (toPGL K).pullT v) hwv =
          Symbol.term (group K).F n w hw -
            Symbol.term (group K).F n ((toPGL K).pullT v) ((toPGL K).pullT_mem hv) :=
        eq_sub_of_add_eq hadd
      rw [hsub, ← (toPGL K).pullGrT_term hv, hv_term, sub_self]
    refine ⟨y + v, ?_, fun k hk => ?_⟩
    · rw [map_add, ← sub_sub]
      exact hdiff
    · rw [map_add, Subalgebra.coe_add, map_add, hydeg k (by omega), zero_add,
        AlgEquiv.apply_symm_apply, homogeneousComponent_of_mem hq_hom, ite_eq_right (by omega)]

theorem pullT_toPGL_surjective : Function.Surjective (toPGL K).pullT := by
  intro z
  let p : SL2.P K := (SL2.tate K).symm ((toSL K).pullT z)
  obtain ⟨y, hw, hydeg⟩ := approximate_tate K z (p.totalDegree + 1)
  refine ⟨y, ?_⟩
  apply sub_eq_zero.mp
  apply toSL_pullT_injective K
  rw [map_zero, map_sub, toSL_pullT_comp_toPGL, PGL2.pullT]
  have hmem : (toSL K).pullT (z - (toPGL K).pullT y) ∈ (SL2.group K).F (p.totalDegree + 1) :=
    (toSL K).pullT_mem hw
  have hpol : (toSL K).pullT z - SL2.tate K (PGL2.tate K y).val =
      SL2.tate K (p - (PGL2.tate K y).val) := by
    rw [map_sub, AlgEquiv.apply_symm_apply]
  rw [map_sub, toSL_pullT_comp_toPGL, PGL2.pullT, hpol] at hmem
  rw [SL2.tate_order, mem_origin_pow_iff] at hmem
  have hzero : p - (PGL2.tate K y).val = 0 := by
    rw [← sum_homogeneousComponent (p - (PGL2.tate K y).val)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k < p.totalDegree + 1
    · exact hmem k hk
    · rw [map_sub, hydeg k (by omega), sub_zero]
      exact homogeneousComponent_eq_zero k p (by omega)
  rw [← neg_sub, hpol, hzero, map_zero, neg_zero]

def pullTEquiv : (PGL2.group K).T ≃ₐ[K] (group K).T :=
  AlgEquiv.ofBijective (toPGL K).pullT ⟨pullT_toPGL_injective K, pullT_toPGL_surjective K⟩

theorem pullTEquiv_apply (z : (PGL2.group K).T) : pullTEquiv K z = (toPGL K).pullT z := rfl

def tate : (group K).T ≃ₐ[K] PGL2.E K :=
  (pullTEquiv K).symm.trans (PGL2.tate K)

theorem pullT_strict (n : ℕ) (z : (PGL2.group K).T) :
    (toPGL K).pullT z ∈ (group K).F n ↔ z ∈ (PGL2.group K).F n := by
  refine ⟨fun h => ?_, (toPGL K).pullT_mem⟩
  rw [← PGL2.pullT_strict K n z, ← toSL_pullT_comp_toPGL]
  exact (toSL K).pullT_mem h

theorem order (n : ℕ) (z : (group K).T) :
    z ∈ (group K).F n ↔ (tate K z).val ∈ SL2.O K ^ n := by
  obtain ⟨y, rfl⟩ := (pullTEquiv K).surjective z
  rw [pullTEquiv_apply, pullT_strict, tate, AlgEquiv.trans_apply, ← pullTEquiv_apply,
    AlgEquiv.symm_apply_apply]
  exact PGL2.order K n y

theorem no_odd_steps {n : ℕ} (hn : Odd n) : (group K).F (n + 1) = (group K).F n := by
  apply le_antisymm (Filtration.down (Nat.le_succ _))
  intro z hz
  obtain ⟨y, rfl⟩ := (pullTEquiv K).surjective z
  rw [pullTEquiv_apply, pullT_strict] at hz ⊢
  rw [PGL2.no_odd_steps K hn]
  exact hz

theorem toSL_pullT (z : (group K).T) :
    (toSL K).pullT z = SL2.tate K (tate K z).val := by
  obtain ⟨y, rfl⟩ := (pullTEquiv K).surjective z
  rw [pullTEquiv_apply, toSL_pullT_comp_toPGL, PGL2.pullT, tate, AlgEquiv.trans_apply,
    ← pullTEquiv_apply, AlgEquiv.symm_apply_apply]

theorem isogeny_pullT (z : (group K).T) :
    (isogeny K).pullT z = (prSL K).pullT (SL2.tate K (tate K z).val) := by
  obtain ⟨y, rfl⟩ := (pullTEquiv K).surjective z
  have h := congrArg (fun f : (SL2Gm.group K).Hom (PGL2.group K) => f.pullT y)
    (toPGL_comp_isogeny K)
  rw [AffineGroup.Hom.pullT_comp, AffineGroup.Hom.pullT_comp] at h
  change (isogeny K).pullT ((toPGL K).pullT y) =
    (prSL K).pullT ((PGL2.projection K).pullT y) at h
  rw [pullTEquiv_apply, h, PGL2.pullT, tate, AlgEquiv.trans_apply, ← pullTEquiv_apply,
    AlgEquiv.symm_apply_apply]

theorem dim_even : ringKrullDim (PGL2.E K) = 2 := by
  have hsq : ∀ b : Plane K, ∃ x : PGL2.E K, (PGL2.E K).val.toRingHom x = b ^ 2 :=
    fun b => ⟨⟨b ^ 2, (PGL2.squares_lt K).le (sq_mem K b)⟩, rfl⟩
  have hker : RingHom.ker (PGL2.E K).val.toRingHom ≤ nilradical (PGL2.E K) := by
    intro x hx
    have h0 : x = 0 := Subtype.ext hx
    rw [h0]
    exact zero_mem _
  have heq : ringKrullDim (PGL2.E K) = ringKrullDim (Plane K) :=
    Local.Squares.dim (f := (PGL2.E K).val.toRingHom) hsq hker
  have h0 : ringKrullDim K = ↑(0 : ℕ) := by
    rw [Nat.cast_zero, ← ringKrullDimZero_iff_ringKrullDim_eq_zero]
    infer_instance
  rw [heq, Local.mvpoly_dim_fin h0 2, zero_add]
  norm_num

theorem dimensions :
    ringKrullDim (group K).T = 2 ∧ ringKrullDim (group K).FirstExt = 2 :=
  ⟨(ringKrullDim_eq_of_ringEquiv (tate K).toRingEquiv).trans (dim_even K),
   (ringKrullDim_eq_of_ringEquiv (cohomology K).toRingEquiv).trans (dim_even K)⟩

end
end CharTwo.GL2
