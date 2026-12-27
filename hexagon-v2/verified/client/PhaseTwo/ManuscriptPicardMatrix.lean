import PhaseTwo.ManuscriptPicardPaths
import PhaseTwo.ManuscriptPicardCoefficients

/-!
# The central weight matrices

Applying a coefficient functional to the universal central matrix
gives an endomorphism commuting with the representation on all tests.
For the dual coefficient of a character this is an idempotent, and the
generic central point acts on that idempotent by the character.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

def Central (j : N.Hom H) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra K T] (z : N.Point T), j.point z ∈ Subgroup.center (H.Point T)

namespace Block

variable {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (ρ : H.Representation V) (d : Module.Basis ι K V)

def universal (j : N.Hom H) : Matrix ι ι C := ρ.pointMatrix d C (j.point N.generic)

theorem universal_apply (i k : ι) :
    universal ρ d j i k = j.pull (ρ.entry d i k) := rfl

omit [DecidableEq ι] in
theorem slice_left (μ : C →ₗ[K] K) (P : Matrix ι ι K) (Z : Matrix ι ι C) :
    (P.map (algebraMap K C) * Z).map μ = P * Z.map μ := by
  ext i k
  rw [Matrix.map_apply,Matrix.mul_apply,map_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.map_apply,Matrix.map_apply,← Algebra.smul_def,map_smul,smul_eq_mul]

omit [DecidableEq ι] in
theorem slice_commute (μ : C →ₗ[K] K) (Z : Matrix ι ι C) (Y : Matrix ι ι T)
    (h : (Z.map (includeLeft : C →ₐ[K] C ⊗[K] T)) * (Y.map (includeRight : T →ₐ[K] C ⊗[K] T)) =
         (Y.map (includeRight : T →ₐ[K] C ⊗[K] T)) * (Z.map (includeLeft : C →ₐ[K] C ⊗[K] T))) :
    ((Z.map μ).map (algebraMap K T))*Y = Y*((Z.map μ).map (algebraMap K T)) := by
  ext i k
  have he := congrArg (fun M : Matrix ι ι (C ⊗[K] T) => CharTwo.slice μ (M i k)) h
  simp only [Matrix.mul_apply,Matrix.map_apply,includeLeft_apply,includeRight_apply,
    tmul_mul_tmul,mul_one,one_mul,map_sum,slice_tmul,Algebra.smul_def] at he
  simp only [Matrix.mul_apply,Matrix.map_apply,he]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem central (hj : Central j) (μ : C →ₗ[K] K) (g : H.Point T) :
    ((universal ρ d j).map μ).map (algebraMap K T) * ρ.pointMatrix d T g =
      ρ.pointMatrix d T g * ((universal ρ d j).map μ).map (algebraMap K T) := by
  apply slice_commute
  let x := Point.extend (includeLeft : C →ₐ[K] C ⊗[K] T) N.generic
  let y := Point.extend (includeRight : T →ₐ[K] C ⊗[K] T) g
  have h := (Subgroup.mem_center_iff.mp (hj _ x) y).symm
  exact (map_mul (ρ.pointMatrix d _) _ _).symm.trans
    ((congrArg (ρ.pointMatrix d _) h).trans (map_mul _ _ _))

theorem eigen (s : Spectrum N) {b : C} (hb : b ∈ s.s) :
    (((universal ρ d j).map (s.atWeight b)).map (algebraMap K C)) * universal ρ d j =
      b • (((universal ρ d j).map (s.atWeight b)).map (algebraMap K C)) := by
  ext i k
  have he := s.eigen b hb (j.pull (ρ.entry d i k))
  rw [j.comul,ρ.entry_comul,map_sum,map_sum] at he
  simp only [Algebra.TensorProduct.map_tmul,slice_tmul,Algebra.smul_def] at he
  simp only [Matrix.mul_apply,Matrix.map_apply,universal_apply,Matrix.smul_apply,smul_eq_mul]
  exact he.trans (mul_comm _ _)

theorem projection (s : Spectrum N) {b : C} (hb : b ∈ s.s) :
    ((universal ρ d j).map (s.atWeight b)) * ((universal ρ d j).map (s.atWeight b)) =
      ((universal ρ d j).map (s.atWeight b)) := by
  let μ := s.atWeight b
  let P := (universal ρ d j).map μ
  rw [← slice_left,eigen ρ d s hb]
  ext i k
  change μ ((b • P.map (algebraMap K C)) i k) = P i k
  rw [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,mul_comm,← Algebra.smul_def,
    map_smul,show μ b = 1 from s.normalize b hb,smul_eq_mul,mul_one]

end Block
end PhaseTwo.ManuscriptPicard.Unipotent
