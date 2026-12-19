import CharTwo.FamilyFlat
import CharTwo.ScalarTate

/-!
# Scalar extension of the extended Rees algebra

For any field extension `L / K` and any filtered `K`-algebra whose filtration
extends by `W'_q = (W_q).map i`, the coefficientwise map on Laurent polynomials
identifies `L ⊗[K] Rees K W ≃ₐ[L] Rees L W'`, commuting with the parameter
`Polynomial K → Polynomial L`. Specializing to `G.T` and `G.F` yields
`L ⊗[K] G.tateRees ≃ₐ[L] (G.extendField L).tateRees` over every characteristic-two
field extension.
-/
namespace CharTwo.FamilyFields
noncomputable section
open Family Symbol Scalar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

section Map
variable (K L : Type) {R S : Type} [Field K] [Field L]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {i : R →+* S} {W : ℕ → Ideal R} [Filtration W] {W' : ℕ → Ideal S} [Filtration W']

/-- Coefficientwise ring homomorphism between extended Rees algebras. -/
def reesIncl (hW : ∀ q : ℕ, (W q).map i = W' q) : Rees K W →+* Rees L W' where
  toFun a :=
    ⟨AddMonoidAlgebra.mapRingHom ℤ i a.val, fun j => by
      change (AddMonoidAlgebra.mapRingHom ℤ i a.val).coeff j ∈ W' (-j).toNat
      rw [AddMonoidAlgebra.coeff_mapRingHom, ← hW (-j).toNat]
      exact Ideal.mem_map_of_mem i (a.property j)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

theorem reesIncl_coeff (hW : ∀ q : ℕ, (W q).map i = W' q) (a : Rees K W) (j : ℤ) :
    (reesIncl K L hW a).val.coeff j = i (a.val.coeff j) :=
  AddMonoidAlgebra.coeff_mapRingHom i a.val j

theorem reesIncl_mon (hW : ∀ q : ℕ, (W q).map i = W' q) (j : ℤ) (x : R) (hx : x ∈ W (-j).toNat) :
    reesIncl K L hW (mon K W j x hx) =
      mon L W' j (i x) (by rw [← hW (-j).toNat]; exact Ideal.mem_map_of_mem i hx) :=
  Subtype.ext (AddMonoidAlgebra.mapRingHom_single i j x)

theorem reesIncl_t (hW : ∀ q : ℕ, (W q).map i = W' q) :
    reesIncl K L hW (t K W) = t L W' := by
  apply Subtype.ext
  change AddMonoidAlgebra.mapRingHom ℤ i (AddMonoidAlgebra.single 1 1) =
    AddMonoidAlgebra.single 1 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

end Map

section General
variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {i : R →+* S} {W : ℕ → Ideal R} [Filtration W] {W' : ℕ → Ideal S} [Filtration W']

theorem reesIncl_scalar (hi : Scalar.Extends K L i) (hW : ∀ q : ℕ, (W q).map i = W' q) (c : K) :
    reesIncl K L hW (algebraMap K (Rees K W) c) =
      algebraMap L (Rees L W') (algebraMap K L c) := by
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  refine Finsupp.ext fun j => ?_
  rw [reesIncl_coeff]
  change i ((AddMonoidAlgebra.single (0 : ℤ) (algebraMap K R c)).coeff j) =
    (AddMonoidAlgebra.single (0 : ℤ) (algebraMap L S (algebraMap K L c))).coeff j
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  by_cases hj : j = 0
  · subst j
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same, hi.scalar]
  · rw [Finsupp.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj, map_zero]

theorem reesIncl_polynomial (hi : Scalar.Extends K L i) (hW : ∀ q : ℕ, (W q).map i = W' q)
    (p : Polynomial K) :
    reesIncl K L hW (algebraMap (Polynomial K) (Rees K W) p) =
      algebraMap (Polynomial L) (Rees L W') (p.map (algebraMap K L)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.map_monomial, Increasing.scalar_polynomial, Increasing.scalar_polynomial,
      Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
      reesIncl_scalar hi hW, reesIncl_t]

theorem reesIncl_extends (hi : Scalar.Extends K L i) (hW : ∀ q : ℕ, (W q).map i = W' q) :
    Scalar.Extends K L (reesIncl K L hW) := by
  apply Scalar.Extends.recognize
  · exact reesIncl_scalar hi hW
  · intro b
    induction b using CharTwo.Family.induction with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | term j y hy =>
      obtain ⟨s, hs⟩ := hi.expand y
      have hmem (k : Idx K L) : hi.part ((basis K L).coord k) y ∈ W (-j).toNat :=
        hi.part_mem _ (by rwa [hW (-j).toNat])
      have heq : mon L W' j y hy =
          ∑ k ∈ s, basis K L k • reesIncl K L hW
            (mon K W j (hi.part ((basis K L).coord k) y) (hmem k)) := by
        apply Subtype.ext
        apply AddMonoidAlgebra.ext
        refine Finsupp.ext fun n => ?_
        rw [mon_val, show (∑ k ∈ s, basis K L k • reesIncl K L hW
            (mon K W j (hi.part ((basis K L).coord k) y) (hmem k))).val =
            ∑ k ∈ s, basis K L k • (reesIncl K L hW
            (mon K W j (hi.part ((basis K L).coord k) y) (hmem k))).val from
            map_sum (Rees L W').val _ s]
        rw [AddMonoidAlgebra.coeff_sum]
        change (Finsupp.single j y) n = Finsupp.applyAddHom n _
        rw [map_sum]
        simp_rw [Finsupp.applyAddHom_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          reesIncl_mon, mon_val, AddMonoidAlgebra.coeff_single]
        by_cases hn : n = j
        · subst n
          simp only [Finsupp.single_eq_same]
          exact hs.symm
        · simp only [Finsupp.single_eq_of_ne hn, smul_zero, Finset.sum_const_zero]
      rw [heq]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · intro s v hz k hk
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    refine Finsupp.ext fun j => ?_
    have hj : ∑ m ∈ s, basis K L m • i ((v m).val.coeff j) = 0 := by
      have h0 := congrArg (fun a : Rees L W' => a.val.coeff j) hz
      rw [show (∑ m ∈ s, basis K L m • reesIncl K L hW (v m)).val =
          ∑ m ∈ s, basis K L m • (reesIncl K L hW (v m)).val from
          map_sum (Rees L W').val _ s,
        AddMonoidAlgebra.coeff_sum] at h0
      change Finsupp.applyAddHom j _ = _ at h0
      rw [map_sum] at h0
      simpa only [Finsupp.applyAddHom_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        reesIncl_coeff, Subalgebra.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h0
    exact hi.independent s (fun m => (v m).val.coeff j) hj hk

/-- Natural `L`-algebra isomorphism `L ⊗[K] Rees K W ≃ₐ[L] Rees L W'`. -/
def extendRees (hi : Scalar.Extends K L i) (hW : ∀ q : ℕ, (W q).map i = W' q) :
    L ⊗[K] Rees K W ≃ₐ[L] Rees L W' :=
  (reesIncl_extends hi hW).equiv

theorem extendRees_one (hi : Scalar.Extends K L i) (hW : ∀ q : ℕ, (W q).map i = W' q)
    (a : Rees K W) :
    extendRees hi hW ((1 : L) ⊗ₜ[K] a) = reesIncl K L hW a :=
  (reesIncl_extends hi hW).equiv_one a

theorem extendRees_tmul (hi : Scalar.Extends K L i) (hW : ∀ q : ℕ, (W q).map i = W' q)
    (c : L) (a : Rees K W) :
    extendRees hi hW (c ⊗ₜ[K] a) = c • reesIncl K L hW a :=
  (reesIncl_extends hi hW).equiv_tmul c a

theorem extendRees_t (hi : Scalar.Extends K L i) (hW : ∀ q : ℕ, (W q).map i = W' q) :
    extendRees hi hW ((1 : L) ⊗ₜ[K] t K W) = t L W' :=
  (extendRees_one hi hW (t K W)).trans (reesIncl_t K L hW)

theorem extendRees_polynomial (hi : Scalar.Extends K L i) (hW : ∀ q : ℕ, (W q).map i = W' q)
    (p : Polynomial K) :
    extendRees hi hW ((1 : L) ⊗ₜ[K] algebraMap (Polynomial K) (Rees K W) p) =
      algebraMap (Polynomial L) (Rees L W') (p.map (algebraMap K L)) :=
  (extendRees_one hi hW _).trans (reesIncl_polynomial hi hW p)

theorem extendRees_smul_poly (hi : Scalar.Extends K L i) (hW : ∀ q : ℕ, (W q).map i = W' q)
    (c : L) (p : Polynomial K) (x : Rees K W) :
    extendRees hi hW (c ⊗ₜ[K] (p • x)) =
      p.map (algebraMap K L) • extendRees hi hW (c ⊗ₜ[K] x) := by
  rw [Algebra.smul_def, Algebra.smul_def, extendRees_tmul, extendRees_tmul,
    map_mul, reesIncl_polynomial hi hW p, mul_smul_comm]

end General

section Group
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]

/-- Canonical ring map `G.tateRees →+* (G.extendField L).tateRees`. -/
def scalarTateRees : G.tateRees →+* (G.extendField L).tateRees :=
  reesIncl K L (G.scalarT_F L)

theorem scalarTateRees_extends : Scalar.Extends K L (scalarTateRees G L) :=
  reesIncl_extends (G.scalarT_extends L) (G.scalarT_F L)

/-- Natural `L`-algebra isomorphism `L ⊗[K] G.tateRees ≃ₐ[L] (G.extendField L).tateRees`. -/
def extendTateRees : L ⊗[K] G.tateRees ≃ₐ[L] (G.extendField L).tateRees :=
  extendRees (G.scalarT_extends L) (G.scalarT_F L)

theorem extendTateRees_one (a : G.tateRees) :
    extendTateRees G L ((1 : L) ⊗ₜ[K] a) = scalarTateRees G L a :=
  extendRees_one (G.scalarT_extends L) (G.scalarT_F L) a

theorem extendTateRees_tmul (c : L) (a : G.tateRees) :
    extendTateRees G L (c ⊗ₜ[K] a) = c • scalarTateRees G L a :=
  extendRees_tmul (G.scalarT_extends L) (G.scalarT_F L) c a

theorem extendTateRees_t :
    extendTateRees G L ((1 : L) ⊗ₜ[K] t K G.F) = t L (G.extendField L).F :=
  extendRees_t (G.scalarT_extends L) (G.scalarT_F L)

theorem extendTateRees_polynomial (p : Polynomial K) :
    extendTateRees G L ((1 : L) ⊗ₜ[K] algebraMap (Polynomial K) G.tateRees p) =
      algebraMap (Polynomial L) (G.extendField L).tateRees (p.map (algebraMap K L)) :=
  extendRees_polynomial (G.scalarT_extends L) (G.scalarT_F L) p

theorem extendTateRees_smul_poly (c : L) (p : Polynomial K) (x : G.tateRees) :
    extendTateRees G L (c ⊗ₜ[K] (p • x)) =
      p.map (algebraMap K L) • extendTateRees G L (c ⊗ₜ[K] x) :=
  extendRees_smul_poly (G.scalarT_extends L) (G.scalarT_F L) c p x

end Group

end
end CharTwo.FamilyFields
