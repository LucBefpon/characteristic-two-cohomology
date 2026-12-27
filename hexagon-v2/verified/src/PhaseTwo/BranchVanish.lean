import PhaseTwo.BranchRelated
import PhaseTwo.RepJetReduced

/-!
# Vanishing to every order in a pointed chart

Artin–Rees for Frobenius on the base gives reducedness of the
chart germ. The Krull intersection factor explicitly clears the
germ denominator.
-/
namespace PhaseTwo.Branch
open CharTwo PhaseTwo.Multiplicity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

variable {f : R →ₐ[K] B} {v : B →ₐ[K] K} {a b : B}

def Vanish (v : B →ₐ[K] K) (a : B) : Prop := ∀ n : ℕ, a ∈ (RingHom.ker v)^n

theorem Vanish.zero (v : B →ₐ[K] K) : Vanish v 0 := fun _ => Submodule.zero_mem _

theorem Vanish.cancel (h : Vanish v (a*b)) (ha : v a ≠ 0) : Vanish v b := by
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have hu : IsUnit (jet v n a) := Rep.unit_from_residue (residue_nil v n) ha
    rw [← jet_eq_zero]
    apply hu.mul_left_cancel
    rw [mul_zero,← map_mul,jet_eq_zero]
    exact h _

theorem Vanish.factor [IsNoetherianRing B] (h : Vanish v a) :
    ∃ t : B, v t = 1 ∧ t*a = 0 := by
  obtain ⟨e,he,ht⟩ := krull_intersection_factor (RingHom.ker v)
  exact ⟨1-e,by rw [map_sub,map_one,RingHom.mem_ker.mp he,sub_zero],
    by rw [sub_mul,ht a h,one_mul,sub_self]⟩

theorem Vanish.maps [IsNoetherianRing B] {C : Type} [CommRing C] [Algebra K C]
    [IsDomain C] {g : B →ₐ[K] C} {w : C →ₐ[K] K}
    (h : Vanish (w.comp g) a) : g a = 0 := by
  obtain ⟨t,ht,hz⟩ := h.factor
  have ht' : g t ≠ 0 := fun he => zero_ne_one (by
    rw [AlgHom.comp_apply,he,map_zero] at ht
    exact ht)
  exact (mul_eq_zero.mp ((map_mul g t a).symm.trans ((congrArg g hz).trans
    (map_zero _)))).resolve_left ht'

variable [IsAlgClosed K] [Algebra.FiniteType K R] [CharP R 2] [IsReduced R]

theorem Vanish.radical (hf : JetAt f v) {e : ℕ} (h : Vanish v (a^e)) :
    Vanish v a := by
  intro n
  obtain ⟨m,hm,he⟩ := Rep.adic_power K (RingHom.ker (v.comp f)) n e
  obtain ⟨r,hr⟩ := hf.approximate m a
  have hp : f (r^e) ∈ (RingHom.ker v)^(m+1) := by
    rw [← jet_eq_zero,map_pow,map_pow,(jet_eq _ _ _ _).mpr hr,← map_pow,jet_eq_zero]
    exact h _
  have hr' := he r ((hf.power_iff _ _).mp hp)
  have hfr := (hf.power_iff n _).mpr hr'
  exact sub_sub_cancel (f r) a ▸ Submodule.sub_mem _ hfr
    (Ideal.pow_le_pow_right (by omega : n ≤ m+1) hr)

end
end PhaseTwo.Branch

