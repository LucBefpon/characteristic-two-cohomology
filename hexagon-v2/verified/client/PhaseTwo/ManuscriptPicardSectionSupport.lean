import PhaseTwo.ManuscriptPicardSectionHeight
import PhaseTwo.ManuscriptSteinbergDensity
import CharTwo.LocalRootSeries
import CharTwo.LocalLongest

/-!
# Adjoint weights through one simple-root factor

A linear functional nonzero on a translated weight vector is nonzero on
a weight shifted by a nonnegative multiple of the root. The inverse in
the adjoint coaction is kept explicitly in every characteristic.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

def Seen (F : G.Flag) (f : G.lie →ₗ[K] K) (a : F.P) :=
  ∃ v, F.T.Weight a v ∧ f v ≠ 0

theorem Seen.signed (g : Geometry d) (h : Seen F f a) (ha : a ≠ 0) :
    a ∈ d.roots ∨ -a ∈ d.roots := by
  obtain ⟨v,hv,hn⟩ := h
  exact g.support a ha v (fun e => hn (by rw [e,map_zero])) hv

variable [Infinite K] (q : F.Parameter a)

theorem series_value (x : G.lie) (t : K) (u : A) :
    (q.series x u).eval t = (localAd (q.u (-t)) x).val.lin u := by
  have he := q.series_map x (Arc.atScalar K t)
  change _ = G.adj (Point.specializeAt t q.path) _ at he
  rw [q.path_at] at he
  have hf := LinearMap.congr_fun he u
  rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Arc.atScalar_eval,
    Algebra.algebraMap_self_apply] at hf
  rw [hf,localAd,PhaseTwo.Manuscript.Forms.Parameter.inv,neg_neg]
  exact LinearMap.congr_fun (G.adj_base (q.u t) x.val.lin) u

theorem coefficient (hv : F.T.Weight b v) (n : ℕ) :
    F.T.Weight (b + (n : ℤ) • a) (q.term v n) := by
  intro t
  apply Subtype.ext
  apply Dual.ext
  intro u
  let g := F.T.τ t
  have he : q.series v ((conjugate g⁻¹).pull u) =
      C (character b t : K) * (q.series v u).comp (C (character a t : K)*X) := by
    apply Polynomial.funext
    intro z
    rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,series_value,series_value,← mul_neg]
    change (localAd g (localAd (q.u (-z)) v)).val.lin u =
      (character b t : K) * (localAd (q.u _) v).val.lin u
    have hg : g * q.u (-z) = q.u ((character a t : K)*(-z)) * g := by
      rw [← q.scales]
      change g * q.u (-z) = g * q.u (-z) * g⁻¹ * g
      rw [inv_mul_cancel_right]
    rw [← localAd_mul,hg,localAd_mul,hv t,map_smul]
    rfl
  change (q.series v ((conjugate g⁻¹).pull u)).coeff n =
    (character _ t : K) * (q.series v u).coeff n
  rw [he,coeff_C_mul,comp_C_mul_X_coeff,character_add,character_smul,zpow_natCast,
    Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc,mul_comm ((q.series v u).coeff n)]

variable [Algebra.FiniteType K A]

theorem shifted_seen (hv : F.T.Weight b v) {t : K} (hn : f (localAd (q.u t) v) ≠ 0) :
    ∃ m : ℕ, Seen F f (b + (m : ℤ) • a) := by
  let := finiteLie G
  obtain ⟨u,rfl⟩ := jetSurjective G f
  have hh : q.series v u ≠ 0 := by
    intro he
    have h := series_value q v (-t) u
    rw [he,eval_zero,neg_neg] at h
    exact hn h.symm
  obtain ⟨m,hm⟩ : ∃ m, (q.series v u).coeff m ≠ 0 := by
    by_contra! h
    exact hh (by ext;rw [coeff_zero,h])
  exact ⟨m,q.term v m,coefficient q hv _,hm⟩

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
