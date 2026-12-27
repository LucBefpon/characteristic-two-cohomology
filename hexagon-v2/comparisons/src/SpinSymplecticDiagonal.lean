import SpinTorusCriterion
import PhaseTwo.ManuscriptLateSpNatural

/-!
# The paired diagonal torus in the actual interleaved symplectic matrix group
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
noncomputable section
open CharTwo CharTwo.AffineGroup
open Orthogonal (Slot Space vec polar mate e f polar_smul polar_vec polar_symm mate_mate)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {n : ℕ}

def weight (t : Fin n → Rˣ) (a : Slot n) : Rˣ :=
  if a.2 then (t a.1)⁻¹ else t a.1

theorem wt_mate (t : Fin n → Rˣ) (a : Slot n) : weight t (mate a) = (weight t a)⁻¹ := by
  rcases a with ⟨i,_|_⟩ <;> simp [weight,mate]

theorem wt_mul (t u : Fin n → Rˣ) (a : Slot n) :
    weight (t*u) a = weight t a * weight u a := by
  rcases a with ⟨i,_|_⟩ <;> simp [weight,mul_comm]

theorem wt_map (u : R →+* S) (t : Fin n → Rˣ) (a : Slot n) :
    u (weight t a) = (weight (fun i => Units.map u.toMonoidHom (t i)) a : S) := by
  rcases a with ⟨i,_|_⟩ <;> rfl

theorem partner (a : Slot n) : polar (vec R a) (vec R (mate a)) = 1 := by
  rw [polar_vec,vec,Pi.single_eq_same]

theorem polar_scale (x y : Space n R) (r s : R) :
    polar (r • x) (s • y) = (r*s) * polar x y := by
  rw [polar_smul,polar_symm,polar_smul,polar_symm y,mul_assoc]

def diagonal (t : Fin n → Rˣ) : Sp.Mat n R :=
  ⟨Sp.built (fun a => (weight t a : R) • vec R a),by
    apply (Sp.polar_matrix _).mpr
    intro a b
    rw [Sp.built_column,Sp.built_column,polar_scale]
    by_cases h : mate a = b
    · subst b
      rw [wt_mate,Units.mul_inv,one_mul]
    rw [polar_vec,vec,Pi.single_eq_of_ne h,mul_zero]⟩

theorem diagonal_act (t : Fin n → Rˣ) (a : Slot n) :
    Sp.act (diagonal t) (vec R a) = (weight t a : R) • vec R a :=
  (Sp.act_vec _ _).trans (Sp.built_column (fun b => (weight t b : R) • vec R b) a)

theorem diagonal_entry (t : Fin n → Rˣ) (a b : Slot n) :
    (diagonal t).val (Sp.place b) (Sp.place a) = if b = a then (weight t a : R) else 0 := by
  have h := congrFun (diagonal_act t a) b
  rw [Sp.act_vec,Sp.column,Pi.smul_apply,smul_eq_mul,vec,Pi.single_apply,mul_ite,mul_one,mul_zero] at h
  exact h

theorem diagonal_apply (t : Fin n → Rˣ) (x : Space n R) (b : Slot n) :
    Sp.act (diagonal t) x b = (weight t b : R)*x b := by
  change (∑ a, x a • Sp.column (diagonal t).val a) b = _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Sp.column,diagonal_entry,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_comm]

def diagHom (n : ℕ) (R : Type) [CommRing R] : (Fin n → Rˣ) →* Sp.Mat n R where
  toFun := diagonal
  map_one' := by
    apply Sp.act_ext
    intro a
    rw [diagonal_act,Sp.act_one,show weight (1 : Fin n → Rˣ) a = 1 by simp [weight],
      Units.val_one,one_smul]
  map_mul' t u := by
    apply Sp.act_ext
    intro a
    rw [Sp.act_mul,diagonal_act,diagonal_act,map_smul,diagonal_act,wt_mul,
      Units.val_mul,smul_smul,mul_comm]

def torusMap (K : Type) [Field K] (n : ℕ) : (Sp.group K n).SplitMap n where
  hom T _ _ := (Sp.points K n T).symm.toMonoidHom.comp (diagHom n T)
  natural := by
    intro T U _ _ _ _ u t
    apply (Sp.points K n U).injective
    apply Subtype.ext
    change (Sp.points K n T ((Sp.points K n T).symm (diagonal t))).val.map u =
      (Sp.points K n U ((Sp.points K n U).symm
        (diagonal (fun i => Units.map u.toRingHom.toMonoidHom (t i))))).val
    rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    ext i j
    obtain ⟨b,rfl⟩ := (Sp.place_bijective n).2 i
    obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 j
    rw [Matrix.map_apply,diagonal_entry,diagonal_entry]
    split
    · exact wt_map u.toRingHom t _
    exact map_zero _

theorem torusMatrix (K : Type) [Field K] [Algebra K R] (t : Fin n → Rˣ) :
    Sp.points K n R ((torusMap K n).hom R t) = diagonal t := (Sp.points K n R).apply_symm_apply _

theorem torusRead (i : Fin n) (t : Fin n → Kˣ) :
    ((torusMap K n).hom K t).eval (Sp.entry K n (Sp.place (e i)) (Sp.place (e i))) = (t i : K) := by
  rw [← Sp.points_entry,torusMatrix,diagonal_entry,ite_eq_left rfl]
  rfl

end
end PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
