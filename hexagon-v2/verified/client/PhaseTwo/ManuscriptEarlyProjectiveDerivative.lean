import PhaseTwo.ManuscriptEarlyProjectiveComul
import PhaseTwo.ManuscriptEarlyProjectiveLinear

/-! # The differential of matrix projectivization -/

namespace PhaseTwo.Manuscript.Projective
noncomputable section
open CharTwo CharTwo.AffineGroup Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

variable (K)

def derivative : Mat K →ₗ[K] Space K where
  toFun X := ratio X 1 + ratio 1 X
  map_add' := by
    intro X Y
    ext ⟨i,l⟩ ⟨j,k⟩
    simp only [Matrix.add_apply,ratio_apply,add_mul,mul_add]
    abel
  map_smul' := by
    intro t X
    ext ⟨i,l⟩ ⟨j,k⟩
    simp only [Matrix.add_apply,ratio_apply,Matrix.smul_apply,RingHom.id_apply,
      smul_eq_mul]
    ring

theorem derivative_apply (X : Mat K) (i j k l : I) :
    derivative K X (i,l) (j,k) =
      X i j * (1 : Mat K) k l + (1 : Mat K) i j * X k l := rfl

variable [CharP K 2]

theorem derivative_square (X : Mat K) :
    derivative K (X*X) = derivative K X * derivative K X := by
  change ratio (X*X) 1 + ratio 1 (X*X) =
    (ratio X 1 + ratio 1 X) * (ratio X 1 + ratio 1 X)
  simp only [add_mul,mul_add,ratio_product,mul_one,one_mul]
  rw [← add_assoc,add_assoc (ratio _ _),CharTwo.twice K,add_zero]

theorem derivative_scalar (X : Mat K) :
    derivative K X = 0 ↔ ∃ c : K, X = c • (1 : Mat K) := by
  constructor
  · intro he
    refine ⟨X 0 0,?_⟩
    ext i j
    have hh := congrArg (fun Y : Space K => Y (i,0) (j,0)) he
    change derivative K X (i,0) (j,0) = 0 at hh
    rw [derivative_apply,Matrix.one_apply_eq,mul_one] at hh
    rw [Matrix.smul_apply,smul_eq_mul,mul_comm,← sub_eq_zero,CharTwo.sub_eq_add]
    exact hh
  rintro ⟨c,rfl⟩
  rw [map_smul,show derivative K (1 : Mat K) = 0 from CharTwo.twice K (ratio 1 (1 : Mat K)),
    smul_zero]

end
end PhaseTwo.Manuscript.Projective
