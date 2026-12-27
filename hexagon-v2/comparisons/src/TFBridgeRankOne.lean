import SpinTorusProjection

/-!
# The missing diagonal map for the three-dimensional quadratic space

The construction with a spare index applies from rank two on. In rank
one we multiply two normalized vectors in the same hyperbolic plane.
This realizes the existing diagonal formula on all test algebras.
-/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
open CharTwo CharTwo.AffineGroup
open SO (Space form)
open Clifford Direct
open _root_.PhaseTwo.ManuscriptLate.SpinComparison.Symplectic (tuple)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {n : ℕ} {alt : Bool} {R : Type} [CommRing R]

private def scaled (alt : Bool) (k : Fin n) (u : Rˣ) : Space n alt R :=
  (u⁻¹).val • E R alt k + u.val • Clifford.F R alt k

private theorem norm_scaled [CharP R 2] (alt : Bool) (k : Fin n) (u : Rˣ) :
    form (scaled alt k u) = 1 := by
  rw [scaled,q_add,SO.form_smul,SO.form_smul,q_E,q_F,mul_zero,mul_zero,zero_add,zero_add,
    B_smul,B_comm,B_smul,B_comm,B_E,Clifford.F,Pi.single_eq_same,mul_one,Units.inv_mul]

theorem plane_diagonal (alt : Bool) (k : Fin n) (u : Rˣ) :
    phi (scaled alt k u) * phi (scaled alt k 1) = diagMap k R (tuple k u) := by
  have nil (b : Bool) : gamma R k b * gamma R k b = 0 := (operators n R).nil k b
  rw [scaled,scaled,inv_one,Units.val_one,one_smul,one_smul,map_add,map_add,
    map_smul,map_smul,phi_E,phi_F,add_mul,smul_mul_assoc,smul_mul_assoc,
    mul_add,mul_add,nil,nil,zero_add,add_zero,diagMap_eq]
  ext x y
  have h₁ : (gamma R k false * gamma R k true) x y =
      if x k = false then (1 : Mat n R) x y else 0 := gamma_proj k false x y
  have h₂ : (gamma R k true * gamma R k false) x y =
      if x k = true then (1 : Mat n R) x y else 0 := gamma_proj k true x y
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,h₁,h₂,
    Matrix.diagonal_apply,unit_weight,ite_eq_left rfl,Matrix.one_apply]
  cases x k <;> simp [mul_ite]

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] [Algebra K R]
attribute [local instance] Direct.finite special_finite

theorem rank_one_lift (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] [Algebra K R]
    (k : Fin 1) (t : Fin 1 → Rˣ) :
    ∃ x : (group K 1 false).Point R, (linear K 1 false).rep R x = diagMap k R t := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨1,Subsingleton.elim _ _⟩
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  have e : tuple k (t k) = t := by
    funext i
    rw [Subsingleton.elim i k]
    simp [tuple]
  have h := (mirror_realizes _ (norm_scaled false k (t k))).mul
    (mirror_realizes _ (norm_scaled false k (1 : Rˣ)))
  rw [plane_diagonal,e] at h
  have he : false = true → 2 ≤ 1 := by simp
  have hs : (special K 1 false).Smooth := (Direct.reductive K (by decide : 0 < 1) he).smooth
  obtain ⟨y,hy⟩ := realizes_special h (by simp) hs (full K 1 false)
  rw [← hy] at h
  exact (linear K 1 false).realizes_range (axis K (by decide) he) (isogeny K (by decide) he).1
    (by decide) hs (full K 1 false) _ y h

variable (K) (k : Fin 1)

/-- The rank-one chart is defined by the same diagonal functor as in higher rank. -/
def rank_one_hom (S : Type) [CommRing S] [Algebra K S] :
    (Fin 1 → Sˣ) →* (group K 1 false).Point S where
  toFun t := (rank_one_lift K k t).choose
  map_one' := Direct.faithful (by rw [(rank_one_lift K k _).choose_spec,map_one,map_one])
  map_mul' x y := by
    apply Direct.faithful
    rw [map_mul ((linear K 1 false).rep S),(rank_one_lift K k _).choose_spec,
      (rank_one_lift K k _).choose_spec,(rank_one_lift K k _).choose_spec,map_mul]

theorem rank_one_hom_diag (t : Fin 1 → Rˣ) :
    (linear K 1 false).rep R (rank_one_hom K k R t) = diagMap k R t :=
  (rank_one_lift K k t).choose_spec

def rank_one : (group K 1 false).SplitMap 1 where
  hom S _ _ := rank_one_hom K k S
  natural := by
    intro S T _ _ _ _ f t
    apply Direct.faithful
    rw [(linear K 1 false).natural,rank_one_hom_diag,rank_one_hom_diag]
    exact diagMap_map k t f.toRingHom

theorem rank_one_diag (t : Fin 1 → Rˣ) :
    (linear K 1 false).rep R ((rank_one K k).hom R t) = diagMap k R t :=
  rank_one_hom_diag K k t

#print axioms plane_diagonal
#print axioms rank_one_lift
#print axioms rank_one
#print axioms rank_one_diag
end PhaseTwo.ManuscriptLate.SpinComparison.AxisImage
end
