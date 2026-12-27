import PhaseTwo.ManuscriptLateEtalePower
import PhaseTwo.ManuscriptLateReduced

/-! # Theorem 12.6, the square-one scheme of the étale cover

The natural pullback is a ring isomorphism on the original equation
schemes. The inverse is obtained by lifting the universal square-one point.
-/
namespace PhaseTwo.ManuscriptLate.EtalePower
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.CoverCommutator
set_option autoImplicit false
set_option maxHeartbeats 760000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing R] [Algebra K R] {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}

abbrev Ring (G : AffineGroup K A) := A ⧸ Inversion.equations G.σ

def generic (G : AffineGroup K A) : G.Point (Ring G) :=
  ⟨Ideal.Quotient.mkₐ K (Inversion.equations G.σ)⟩

theorem generic_sq (G : AffineGroup K A) : generic G ^ 2 = 1 :=
  (raw_group_test _).mp (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)

def evaluate {x : G.Point R} (hx : x^2 = 1) : Ring G →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ x.eval (fun _ h => (raw_group_test x).mpr hx h)

theorem generic_evaluate {x : G.Point R} (hx : x^2 = 1) :
    Point.extend (evaluate hx) (generic G) = x := by
  apply Point.ext
  rfl

theorem maps_ext {p q : Ring G →ₐ[K] R}
    (h : Point.extend p (generic G) = Point.extend q (generic G)) : p = q := by
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun g => g.eval a) h

def pull (π : Y.Hom G) : Ring G →ₐ[K] Ring Y :=
  evaluate (x := π.point (generic Y)) (by rw [← map_pow,generic_sq,map_one])

theorem pull_generic (π : Y.Hom G) :
    Point.extend (pull π) (generic G) = π.point (generic Y) := generic_evaluate _

theorem bijective {n : ℕ} (hπ : CentralIsogeny π) (hn : Odd n) (h : Kills π n) :
    Function.Bijective (pull π) := by
  obtain ⟨z,hz,he⟩ := lift hπ hn h (generic G) (generic_sq G)
  let s := evaluate hz
  have hs : Point.extend s (generic Y) = z := generic_evaluate hz
  have hl : s.comp (pull π) = AlgHom.id K _ := by
    apply maps_ext
    rw [← extend_comp,pull_generic,← extend_point,hs,he]
    rfl
  have hr : (pull π).comp s = AlgHom.id K _ := by
    apply maps_ext
    rw [← extend_comp,hs]
    change Point.extend (pull π) z = generic Y
    apply unique hπ hn h _ (generic_sq Y)
    · rw [extend_point,he,pull_generic]
    rw [← map_pow,hz,map_one]
  exact ⟨Function.LeftInverse.injective (g := s) (fun x => DFunLike.congr_fun hl x),
    Function.RightInverse.surjective (g := s) (fun x => DFunLike.congr_fun hr x)⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

def groupEquiv (red : Y.Reductive) (hπ : CentralIsogeny π) (he : Etale.Certificate π.pull) :
    Ring G ≃ₐ[K] Ring Y :=
  AlgEquiv.ofBijective (pull π) (by
    obtain ⟨n,hn,h⟩ := odd_kernel red hπ he
    exact bijective hπ hn h)

theorem group_reduced_iff (red : Y.Reductive) (hπ : CentralIsogeny π)
    (he : Etale.Certificate π.pull) :
    IsReduced (A ⧸ Inversion.equations G.σ) ↔ IsReduced (B ⧸ Inversion.equations Y.σ) := by
  let e := groupEquiv red hπ he
  exact ⟨fun _ => isReduced_of_injective e.symm e.symm.injective,
    fun _ => isReduced_of_injective e e.injective⟩

end
end PhaseTwo.ManuscriptLate.EtalePower
