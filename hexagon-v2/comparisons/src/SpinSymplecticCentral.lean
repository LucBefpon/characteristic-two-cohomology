import SpinSymplecticDiagonal

/-!
# Separation of weights and the centralizer of the diagonal torus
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

variable [CharP K 2] [Infinite K]

theorem choose_scale (K : Type) [Field K] [CharP K 2] [Infinite K] :
    ∃ r : Kˣ, r ≠ 1 ∧ (r.val)^2 ≠ 1 ∧ r ≠ r⁻¹ := by
  classical
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
  let r : Kˣ := Units.mk0 x hx.1
  have h : r ≠ 1 := fun e => hx.2 (congrArg Units.val e)
  have h₂ : r.val^2 ≠ 1 := fun e => h
    (Units.ext (frobenius_inj K 2 (e.trans (one_pow _).symm)))
  refine ⟨r,h,h₂,fun he => h₂ ?_⟩
  rw [sq]
  conv => rhs; rw [← Units.mul_inv r]
  exact congrArg (r.val * ·) (congrArg Units.val he)

def tuple (i : Fin n) (r : Rˣ) : Fin n → Rˣ := fun j => if j = i then r else 1

theorem separate {a b : Slot n} (hab : b ≠ a) :
    ∃ t : Fin n → Kˣ, (weight t b : K) ≠ (weight t a : K) := by
  obtain ⟨r,hr,_,hr'⟩ := choose_scale K
  refine ⟨tuple a.1 r,fun h => ?_⟩
  have e := Units.ext h
  by_cases h₁ : b.1 = a.1
  · rcases a with ⟨i,_|_⟩ <;> rcases b with ⟨j,_|_⟩ <;>
      change j = i at h₁ <;> subst j
    · exact hab rfl
    · exact hr' (by simpa [weight,tuple] using e.symm)
    · exact hr' (by simpa [weight,tuple] using e)
    exact hab rfl
  have hb : weight (tuple a.1 r) b = 1 := by simp [weight,tuple,h₁]
  rw [hb] at e
  unfold weight at e
  split at e
  · exact hr (by simpa [tuple] using e.symm)
  exact hr (by simpa [tuple] using e.symm)

theorem central_matrix (g : Sp.Mat n K)
    (hg : ∀ t, diagonal t * g = g * diagonal t) : ∃ t, diagonal t = g := by
  let d (a : Slot n) := Sp.act g (vec K a) a
  have hd (a : Slot n) : Sp.act g (vec K a) = d a • vec K a := by
    funext b
    by_cases h : b = a
    · subst b
      simp [d,vec]
    obtain ⟨t,ht⟩ := separate (K := K) h
    have e := congrArg (fun m : Sp.Mat n K => Sp.act m (vec K a) b) (hg t)
    rw [Sp.act_mul,Sp.act_mul,diagonal_apply,diagonal_act,map_smul,Pi.smul_apply,
      smul_eq_mul] at e
    have hv : Sp.act g (vec K a) b = 0 := by
      by_contra hn
      exact ht (mul_right_cancel₀ hn e)
    rw [hv,Pi.smul_apply,vec,Pi.single_eq_of_ne h,smul_zero]
  have hp (a : Slot n) : d a * d (mate a) = 1 := by
    have e := Sp.act_symp g (vec K a) (vec K (mate a))
    rwa [hd,hd,polar_scale,partner,mul_one] at e
  let t (i : Fin n) : Kˣ := ⟨d (e i),d (f i),hp (e i),hp (f i)⟩
  refine ⟨t,Sp.act_ext ?_⟩
  intro a
  rw [diagonal_act,hd]
  rcases a with ⟨i,_|_⟩ <;> rfl

theorem torusCentral (x : (Sp.group K n).Point K)
    (hx : ∀ t, (torusMap K n).hom K t * x = x * (torusMap K n).hom K t) :
    x ∈ ((torusMap K n).hom K).range := by
  have hc (t) : diagonal t * Sp.points K n K x = Sp.points K n K x * diagonal t := by
    rw [← torusMatrix K,← map_mul,← map_mul,hx]
  obtain ⟨t,ht⟩ := central_matrix _ hc
  exact ⟨t,(Sp.points K n K).injective ((torusMatrix K t).trans ht)⟩

end
end PhaseTwo.ManuscriptLate.SpinComparison.Symplectic
