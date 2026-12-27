import Frontier.CechStatement

/-! # Finite lifting in a bounded double complex -/
namespace Frontier.Cech
set_option autoImplicit false
variable {A : Type} [AddCommGroup A] {width : ℕ}
  {grade : ℕ → ℤ → A → Prop} {h v : A →+ A}

theorem correct (g : Grid width grade h v) (u : upper grade h v)
    (fuel : ℕ) {n : ℤ} (hn : 0 < n) {p : ℕ} (bd : width ≤ p + fuel)
    {x y : A} (gx : grade p n x) (gy : grade (p+1) n y)
    (e : h x = v y) : ∃ a, grade p (n-1) a ∧ h (x - v a) = 0 := by
  induction fuel generalizing p x y with
  | zero =>
    refine ⟨0, g.zero _ _, ?_⟩
    rw [map_zero, sub_zero]
    exact g.stop (g.horizontal gx) (by omega)
  | succ fuel ih =>
    have cyc : v (h y) = 0 := by rw [g.commute, ← e, g.hsquare]
    obtain ⟨z,w,gz,vz,gw,hw⟩ := u p (n+1) (by omega) (h y)
      (g.horizontal gy) cyc ⟨0,g.zero _ _,by rw [g.hsquare, map_zero]⟩
    rw [show n+1-1=n by omega] at gz gw
    have step : h (y - z) = v w := by rw [map_sub, hw, add_sub_cancel_left]
    obtain ⟨t,gt,ht⟩ := ih (p := p+1) (by omega) (g.sub gy gz) gw step
    have gt' := g.vertical gt
    rw [show n-1+1=n by omega] at gt'
    obtain ⟨a,ga,ha⟩ := g.exact hn (g.sub (g.sub gy gz) gt') ht
    have he : h (v a) = v y := by
      rw [← g.commute, ← ha, map_sub, map_sub, vz, g.vsquare, sub_zero, sub_zero]
    exact ⟨a,ga,by rw [map_sub, e, he, sub_self]⟩

theorem eliminate (g : Grid width grade h v) (u : upper grade h v)
    (n : ℤ) (hn : 0 < n) : first grade h v n := by
  rintro x gx _ ⟨y,gy,e⟩
  obtain ⟨a,ga,ha⟩ := correct g u width hn (by omega) gx gy e
  have gva := g.vertical ga
  rw [show n-1+1=n by omega] at gva
  exact ⟨a,ga,sub_eq_zero.mp (g.start hn (g.sub gx gva) ha)⟩

theorem extend (g : Grid width grade h v) (u : upper grade h v)
    (n : ℤ) (hn : 0 < n) : column grade h v 0 n := by
  rintro x gx vx ⟨y,gy,e⟩
  obtain ⟨a,ga,ha⟩ := correct g u width hn (by omega) gx gy e
  have gva := g.vertical ga
  rw [show n-1+1=n by omega] at gva
  obtain ⟨z,gz,hz⟩ := g.exact hn (g.sub gx gva) ha
  have gvz := g.vertical gz
  rw [show n-1+1=n by omega] at gvz
  refine ⟨z,a,gz,g.start hn gvz ?_,ga,(sub_eq_iff_eq_add.mp hz)⟩
  rw [← g.commute, ← hz, map_sub, vx, g.vsquare, sub_zero]

theorem solution : exclusionStatement := by
  intro M _ k gr a b g u n hn
  exact ⟨eliminate g u n hn, extend g u n hn⟩

end Frontier.Cech
