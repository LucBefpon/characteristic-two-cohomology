import PhaseTwo.ManuscriptBoundRootDerivative

/-! # Corollary 10.3, testing dominance on local Artin rings -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

/-- A test for a function whose zero set contains an endomorphism of
every infinitesimal neighbourhood with injective differential. -/
def Tests (H : Subgroup (G.Point K)) (z : A) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (e : R →ₐ[K] K),
    IsNilpotent (RingHom.ker e) → ∀ p : G.Point R, Point.extend e p = 1 →
    InSubgroup H p → Function.Surjective p.eval →
    ∃ x : G.Point R, Point.extend e x = 1 ∧ InSubgroup H x ∧ x.eval z = 0 ∧
      ∀ L, LeibnizAt e L → (∀ a, L (x.eval a) = 0) → L = 0

variable [Algebra.FiniteType K A] {z : A}

theorem Tests.order (h : Tests H z) (n : ℕ) (hn : n ≠ 0) :
    z ∈ vanishIdeal (H : Set (G.Point K)) ⊔ G.m^n := by
  let J := vanishIdeal (H : Set (G.Point K)) ⊔ G.m^n
  let R := A ⧸ J
  let q := Ideal.Quotient.mkₐ K J
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective K _
  have hJ : J ≤ G.m := sup_le (vanishIdeal_le H) (Ideal.pow_le_self hn)
  let e := Ideal.Quotient.liftₐ J G.ε (fun a ha => (G.mem_m _).mp (hJ ha))
  have hm : RingHom.ker e = G.m.map q := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective q hq,RingHom.mem_ker]
    constructor
    · obtain ⟨a,rfl⟩ := hq x
      exact fun ha => ⟨a,(G.mem_m _).mpr ha,rfl⟩
    rintro ⟨a,ha,rfl⟩
    exact (G.mem_m _).mp ha
  have hn' : (RingHom.ker e)^n = ⊥ := by
    rw [hm,← Ideal.map_pow,Ideal.map_eq_bot_iff_le_ker]
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ J from (le_sup_right : G.m^n ≤ J) ha)
  have hp : Point.extend e (⟨q⟩ : G.Point R) = 1 := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Point.extend_eval,Point.one_eval,Algebra.algebraMap_self_apply]
    rfl
  have ht : InSubgroup H (⟨q⟩ : G.Point R) := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ J from (le_sup_left : vanishIdeal (H : Set (G.Point K)) ≤ J) ha)
  obtain ⟨x,hx,hs,hz,hd⟩ := h R e ⟨n,hn'⟩ _ hp ht hq
  have hm' : G.m.map x.eval ≤ RingHom.ker e := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change e (x.eval a) = 0
    rw [at_identity hx]
    exact (G.mem_m _).mp ha
  have hk : J ≤ RingHom.ker x.eval := by
    refine sup_le (fun a ha => hs _ ha) ?_
    rw [← Ideal.map_eq_bot_iff_le_ker,Ideal.map_pow]
    exact le_bot_iff.mp ((Ideal.pow_right_mono hm' n).trans_eq hn')
  let u := Ideal.Quotient.liftₐ J x.eval (fun a ha => hk ha)
  have hu : Function.Surjective u := by
    intro b
    obtain ⟨a,ha⟩ := artin_surjective e x.eval ⟨n,hn'⟩ hd b
    exact ⟨q a,ha⟩
  let := artin_finite e ⟨n,hn'⟩
  have hi : Function.Injective u := LinearMap.injective_iff_surjective.mpr
    (show Function.Surjective u.toLinearMap from hu)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hi (show u (q z) = u 0 from hz.trans (map_zero u).symm))

theorem Tests.vanish (h : Tests H z) (hc : G.Connected (H : Set (G.Point K))) :
    ∀ g ∈ H, g.eval z = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (H : Set (G.Point K))
  let q := Ideal.Quotient.mk I
  let m := G.m.map q
  have hm : ∀ n : ℕ, q z ∈ m ^ n := by
    intro n
    by_cases hn : n = 0
    · rw [hn,pow_zero,Ideal.one_eq_top];trivial
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (h.order n hn)
    rw [show m = _ from rfl,← Ideal.map_pow,map_add,
      show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_add]
    exact Ideal.mem_map_of_mem q hy
  have ht : m ≠ ⊤ := by
    intro he
    obtain ⟨y,hy,hy'⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
      (m.eq_top_iff_one.mp he)
    have h1 : y - 1 ∈ I := Ideal.Quotient.eq.mp (hy'.trans (map_one q).symm)
    have h2 : 1 ∈ G.m := by
      simpa only [sub_sub_cancel] using G.m.sub_mem hy (vanishIdeal_le H h1)
    exact one_ne_zero ((map_one G.ε).symm.trans ((G.mem_m _).mp h2))
  let _ : I.IsPrime := hc.prime
  exact Ideal.Quotient.eq_zero_iff_mem.mp (CharTwo.adic_separated m ht hm)

end
end PhaseTwo.ManuscriptBound
