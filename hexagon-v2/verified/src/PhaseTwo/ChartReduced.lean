import PhaseTwo.ChartImmersion
import PhaseTwo.RepLiePresentation

/-!
# Detection of equations on the open product

This works for any reduced finite-type coefficient ring. The test
includes the case of a divisor with zero components.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]

open MvPolynomial
variable {r : ℕ} {T : N.Torus r} {ι : Type} (d : Frame T)
    (f : N.rightInvariants T.τ.range →ₐ[K] C)

variable [IsAlgClosed K]

theorem detects [Algebra.FiniteType K C] [IsReduced C]
    {x : C} (h : ∀ p : C →ₐ[K] K, p x = 0) : x = 0 := by
  apply IsNilpotent.eq_zero
  exact (Vertex.vanishes_iff_radical K ⊥ x).mp (fun p _ => h p)

theorem away_detects [Algebra.FiniteType K C] [IsReduced C] {t : C}
    {x : Localization.Away t} (h : ∀ p : Localization.Away t →ₐ[K] K, p x = 0) :
    x = 0 := by
  obtain ⟨⟨a,⟨_,⟨k,rfl⟩⟩⟩,he⟩ := IsLocalization.surj (Submonoid.powers t) x
  change x * loc K t (t^k) = loc K t a at he
  have ha : t*a = 0 := by
    apply detects (K := K)
    intro v
    rw [map_mul]
    by_cases hv : v t = 0
    · rw [hv,zero_mul]
    let p := awayLiftAlgHom v (isUnit_iff_ne_zero.mpr hv)
    have he' := congrArg p he
    rw [map_mul,h,zero_mul] at he'
    exact mul_eq_zero.mpr (Or.inr (he'.trans (DFunLike.congr_fun
      (loc_eval (y := v) (isUnit_iff_ne_zero.mpr hv)) a)).symm)
  have hz : loc K t a = 0 := (loc_unit K t).mul_left_eq_zero.mp
    (by rw [← map_mul,mul_comm,ha,map_zero])
  have hu : IsUnit (loc K t (t^k)) := by rw [map_pow]; exact (loc_unit K t).pow k
  apply hu.mul_right_cancel
  rw [he,hz,zero_mul]

variable [IsReduced C] [Algebra.FiniteType K C] [Finite ι]

theorem piece_reduced : IsReduced (Piece d f ι) := by
  let := mv_reduced (K := K) (R := C) (I := ι ⊕ Fin r)
  let := poly_type K (ι ⊕ Fin r) C
  exact ⟨fun _ hx => away_detects (K := K) (fun p => (hx.map p).eq_zero)⟩

omit [IsAlgClosed K] [IsReduced C] in
theorem piece_type : Algebra.FiniteType K (Piece d f ι) := by
  let := poly_type K (ι ⊕ Fin r) C
  exact loc_type K _

variable {d f}

theorem induces {p : A →ₐ[K] R} (hp : Function.Surjective p)
    (i : A →ₐ[K] Piece d f ι)
    (h : ∀ v : Piece d f ι →ₐ[K] K, ∃ y : R →ₐ[K] K, v.comp i = y.comp p) :
    ∃! φ : R →ₐ[K] Piece d f ι, φ.comp p = i := by
  let := piece_reduced (ι := ι) d f
  let := piece_type (ι := ι) d f
  have hk : RingHom.ker p ≤ RingHom.ker i := by
    intro a ha
    apply detects (K := K)
    intro v
    obtain ⟨y,hy⟩ := h v
    exact (DFunLike.congr_fun hy a).trans (by rw [AlgHom.comp_apply,RingHom.mem_ker.mp ha,map_zero])
  refine ⟨_,AlgHom.liftOfSurjective_comp p hp i hk,fun φ hφ => AlgHom.ext fun x => ?_⟩
  obtain ⟨a,rfl⟩ := hp x
  exact DFunLike.congr_fun (hφ.trans (AlgHom.liftOfSurjective_comp p hp i hk).symm) a

end
end PhaseTwo.Chart
