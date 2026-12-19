import CharTwo.GeoScaled
import CharTwo.SymbolCascadeSwitch

/-!
# Uniqueness of a root parameter over a test algebra

We permit an independent dilation by an arbitrary element of R,
including zero. The coefficient in order one determines that dilation.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}


open Polynomial CharTwo.Lattice
variable {F : G.Flag} {d : F.Data} {a : F.P} {P Q : G.Point R[X]} {n : ℕ}


def rescale (P : G.Point K[X]) (c : R) : G.Point R[X] :=
  Point.extend (Polynomial.aeval (C c * X)) P

theorem stretch_C (b c : R) : stretch K c (C b) = C b := by rw [stretch_apply,C_comp]
theorem stretch_X (c : R) : stretch K c X = C c * X := by rw [stretch_apply,X_comp]

theorem rescale_eval (q : G.Point K[X]) (c : R) (b : A) :
    (rescale q c).eval b = ((q.eval b).map (algebraMap K R)).comp (C c * X) := by
  have he : (aeval (C c * X) : K[X] →ₐ[K] R[X]) =
      (stretch K c).comp (mapAlgHom (Algebra.ofId K R)) := by
    apply Polynomial.algHom_ext
    rw [aeval_X,AlgHom.comp_apply]
    change _ = stretch K c (Polynomial.map (algebraMap K R) X)
    rw [map_X,stretch_X]
  rw [rescale,extend_eval,he]
  rfl

theorem rescale_one (q : G.Point K[X]) : rescale q (1 : K) = q := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  rw [rescale_eval,map_one,one_mul,comp_X,Algebra.algebraMap_self,map_id]

theorem rescale_coeff (q : G.Point K[X]) (c : R) (b : A) :
    ((rescale q c).eval b).coeff 1 = algebraMap K R ((q.eval b).coeff 1) * c := by
  rw [rescale_eval,comp_C_mul_X_coeff,coeff_map,pow_one]

theorem rescale_zero (q : G.Point K[X]) (c : R) :
    Point.extend (atZero K) (rescale q c) = base R (specializeAt 0 q) := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  rw [extend_eval,atZero_apply,rescale_eval,eval_comp,eval_mul,eval_C,eval_X,
    mul_zero,eval_zero_map,base,extend_eval,specializeAt_eval]
  rfl

theorem rescale_stretch (q : G.Point K[X]) (c : R) (k : K) :
    rescale (Point.extend (stretch K k) q) c =
      Point.extend (stretch K (algebraMap K R k)) (rescale q c) := by
  have he : (aeval (C c * X)).comp (stretch K k) =
      (stretch K (algebraMap K R k)).comp (aeval (C c * X) : K[X] →ₐ[K] R[X]) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,stretch_X,map_mul,aeval_C,Polynomial.algebraMap_apply,aeval_X,
      AlgHom.comp_apply,aeval_X,map_mul,stretch_C,stretch_X,mul_left_comm]
  apply Point.ext
  apply AlgHom.ext
  intro b
  exact DFunLike.congr_fun he (q.eval b)

variable [Infinite K]

theorem parameter_scaled (q : F.Parameter a) : Scaled F a q.path where
  center := by
    change Point.specializeAt 0 q.path = 1
    rw [q.path_at,q.zero]
  scaling t := by
    apply polynomial_ext
    intro x
    rw [map_mul,map_mul,map_inv]
    have hb (g : G.Point K) : specializeAt x (base K[X] g) = g := extend_base _ _
    rw [hb,q.path_at,q.scales]
    apply Point.ext
    apply AlgHom.ext
    intro b
    rw [← q.path_at,specializeAt_eval,specializeAt_eval,extend_eval,stretch_apply,eval_comp,
      eval_mul,eval_C,eval_X,Algebra.algebraMap_self_apply]

theorem rescale_scaled (q : F.Parameter a) (c : R) : Scaled F a (rescale q.path c) where
  center := by rw [rescale_zero,q.path_at,q.zero,base_one]
  scaling t := by
    rw [← rescale_stretch]
    have he := (parameter_scaled q).scaling t
    rw [Algebra.algebraMap_self_apply] at he
    rw [← he,rescale,rescale,map_mul,map_mul,map_inv,extend_base]

variable [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2]

theorem Scaled.dilation (h : Scaled F a P) (q : F.Parameter a)
    (hne : q.vector ≠ 0)
    (hw : ∀ v : G.lie, F.T.Weight a v → ∃ c : K, v = c • q.vector) :
    ∃ c : R, ∀ z, (P.eval z).coeff 1 = ((rescale q.path c).eval z).coeff 1 := by
  obtain ⟨b,hb⟩ : ∃ b, q.vector.val.lin b ≠ 0 := by
    by_contra! he
    exact hne (Subtype.ext (Dual.ext he))
  refine ⟨(q.vector.val.lin b)⁻¹ • (P.eval b).coeff 1,fun z => ?_⟩
  rw [rescale_coeff,← q.vector_apply,← Algebra.smul_def]
  apply Representation.dual_ext (K := K)
  intro u
  have hw' := tangent_weight h (by decide : 0 < 1) (first_flat P) u
  rw [Nat.cast_one,one_smul] at hw'
  obtain ⟨c,hc⟩ := hw _ hw'
  have he (x : A) : u ((P.eval x).coeff 1) = c * q.vector.val.lin x := by
    rw [← tangent_apply h (by decide : 0 < 1) (first_flat P),hc]
    rfl
  rw [map_smul,map_smul,he,he,smul_eq_mul,smul_eq_mul,
    mul_comm c (q.vector.val.lin b),inv_mul_cancel_left₀ hb,mul_comm]

theorem Scaled.rescaled_minus {p : d.RootGroups} (hs : p.RootSpaces) (hr : d.NoDouble)
    (ha : a ∈ d.roots) (h : Scaled F (-a) P) :
    ∃ c : R, P = rescale (p.root a ha).minus.path c := by
  obtain ⟨c,hc⟩ := h.dilation _ (hs.minus_nonzero ha) (hs.minus a ha)
  exact ⟨c,h.unique (rescale_scaled _ c) hs.support hr
    ((d.mem_signedRoots _).mpr (Or.inr (by rwa [neg_neg]))) hc⟩

end
end CharTwo.Geometric
