import PhaseTwo.ManuscriptLateSpInterleave

/-! # Proposition 12.1, natural symplectic action and transvections -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Orthogonal

def act (g : Mat n R) : Module.End R (Space n R) where
  toFun x := ∑ a, x a • column g.val a
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem act_vec (g : Mat n R) (a : Slot n) : act g (vec R a) = column g.val a := by
  change ∑ i, vec R a i • column g.val i = _
  simp [vec,Pi.single_apply]

theorem act_ext {g h : Mat n R} (he : ∀ a, act g (vec R a) = act h (vec R a)) : g = h := by
  apply Subtype.ext
  ext i j
  obtain ⟨a,rfl⟩ := (place_bijective n).2 j
  obtain ⟨b,rfl⟩ := (place_bijective n).2 i
  simpa only [act_vec,column] using congrFun (he a) b

theorem act_one (x : Space n R) : act 1 x = x := by
  change ∑ i, x i • column (1 : M n R) i = _
  simp only [column_one,sum_vec]

theorem act_mul (g h : Mat n R) (x : Space n R) : act (g*h) x = act g (act h x) := by
  have he (i : Slot n) : act (g*h) (vec R i) = act g (act h (vec R i)) := by
    rw [act_vec,act_vec]
    funext j
    change (g.val*h.val) (place j) (place i) =
      (∑ a, column h.val i a • column g.val a) j
    rw [Matrix.mul_apply,← Equiv.sum_comp (order n),Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← sum_vec x]
  simp only [map_sum,map_smul,he]

def acts (n : ℕ) (R : Type) [CommRing R] : Mat n R →* Module.End R (Space n R) where
  toFun := act
  map_one' := LinearMap.ext act_one
  map_mul' g h := LinearMap.ext (act_mul g h)

theorem act_symp (g : Mat n R) (x y : Space n R) : polar (act g x) (act g y) = polar x y := by
  have he (i j : Slot n) : polar (act g (vec R i)) (act g (vec R j)) =
      polar (vec R i) (vec R j) := by rw [act_vec,act_vec,(polar_matrix _).mp g.property]
  have hy (j : Slot n) : polar (act g x) (act g (vec R j)) = polar x (vec R j) := by
    rw [← sum_vec x]
    simp only [map_sum,map_smul,polar_sum,polar_smul,he]
  rw [← sum_vec y,polar_symm,polar_symm x]
  simp only [map_sum,map_smul,polar_sum,polar_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [polar_symm,hy,polar_symm]

def built (u : Slot n → Space n R) : M n R :=
  Matrix.of fun i j => u ((order n).symm j) ((order n).symm i)

omit [CommRing R] in
theorem built_column (u : Slot n → Space n R) (a : Slot n) : column (built u) a = u a := by
  funext b
  change u ((order n).symm (order n a)) ((order n).symm (order n b)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

variable [CharP R 2]

def shift (v : Space n R) (t : R) : Mat n R :=
  ⟨built (fun a => vec R a + (polar v (vec R a)*t) • v),by
    apply (polar_matrix _).mpr
    intro a b
    have hv : polar v v = 0 := by rw [polar_half,CharTwo.add_self_eq_zero]
    rw [built_column,built_column,polar_add,polar_smul,polar_symm (vec R a),polar_add,
      polar_smul,polar_symm (vec R b),polar_symm v (vec R b + _),polar_add,polar_smul,
      hv,mul_zero,add_zero,polar_symm (vec R b),add_assoc]
    rw [show polar v (vec R b)*t*polar v (vec R a) =
      polar v (vec R a)*t*polar v (vec R b) by ring,CharTwo.add_self_eq_zero,add_zero]⟩

theorem act_shift (v : Space n R) (t : R) (x : Space n R) :
    act (shift v t) x = x + (polar v x*t) • v := by
  change ∑ a, x a • column (built (fun b => vec R b + (polar v (vec R b)*t) • v)) a = _
  simp only [built_column,smul_add,Finset.sum_add_distrib,sum_vec,smul_smul,← Finset.sum_smul]
  apply congrArg (x + ·)
  apply congrArg (· • v)
  have h := polar_sum Finset.univ (fun a => x a • vec R a) v
  rw [sum_vec] at h
  rw [polar_symm v x,h,Finset.sum_mul]
  simp only [polar_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [polar_symm,mul_assoc]
end
end PhaseTwo.ManuscriptLate.Sp
