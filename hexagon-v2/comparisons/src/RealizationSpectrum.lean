import RealizationJordan

/-! # A connected regular action with a bounded finite spectrum

A common power of all eigenvalues is one. The determinant of the
geometric sum distinguishes the identity eigenvalue on a dense open.
Regularity of matrix coefficients extends unipotence to every point.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization
open Module Module.End CharTwo CharTwo.Symbol CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {L V B : Type} [Field L] [CommRing B] [Algebra L B] {G : AffineGroup L B}
  [AddCommGroup V] [Module L V] [Module.Finite L V]
  {C : Subgroup (G.Point L)} {π : Action L C V}

theorem regularDifference (reg : RegularOn π) (n : ℕ) (v : V) (e : Dual L V) :
    ∃ a : B, ∀ g : C, g.val.eval a = e (((π g - 1)^n) v) := by
  induction n generalizing v with
  | zero =>
    exact ⟨algebraMap L B (e v),fun g => by rw [pow_zero,one_apply_eq_self,AlgHom.commutes];rfl⟩
  | succ n ih =>
    let b := Module.finBasis L V
    choose a ha using fun i => reg v (b.coord i)
    choose c hc using fun i => ih (b i)
    refine ⟨∑ i, (a i - algebraMap L B (b.coord i v)) * c i,fun g => ?_⟩
    rw [pow_succ,mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self]
    conv_rhs => rw [← b.sum_repr (π g v-v)]
    simp only [map_sum,map_smul,smul_eq_mul,map_mul,map_sub,AlgHom.commutes,
      Algebra.algebraMap_self_apply,ha,hc,Module.Basis.coord_apply,Finsupp.sub_apply]

theorem unipotentOfEigen [IsAlgClosed L] (f : End L V)
    (h : ∀ a : L, ∀ v : V, v ≠ 0 → f v = a • v → a = 1) :
    (f-1)^finrank L V = 0 := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ f.maxGenEigenspace 1 := by
    have hs : ⨆ a, f.maxGenEigenspace a ≤ f.maxGenEigenspace 1 := by
      apply iSup_le
      intro a
      by_cases he : a = 1
      · rw [he]
      have hi : Function.Injective (f-a • 1 : End L V) := by
        apply LinearMap.ker_eq_bot.mp
        apply LinearMap.ker_eq_bot'.mpr
        intro v hv
        by_contra hn
        exact he (h a v hn (sub_eq_zero.mp hv))
      intro v hv
      obtain ⟨k,hk⟩ := (mem_maxGenEigenspace _ _ _).mp hv
      have hz : v = 0 := by
        induction k generalizing v with
        | zero => rwa [pow_zero,one_apply_eq_self] at hk
        | succ k ih =>
          rw [pow_succ',mul_apply_eq_comp] at hk
          exact ih hv (hi (hk.trans (map_zero _).symm))
      rw [hz]
      exact Submodule.zero_mem _
    exact hs (by rw [primarySpan]; exact Submodule.mem_top)
  rw [maxGenEigenspace_eq_genEigenspace_finrank,genEigenspace_nat,one_smul,LinearMap.mem_ker] at hx
  exact hx

theorem powerEigen [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B]
    (hc : G.Connected (C : Set (G.Point L))) (reg : RegularOn π)
    {m : ℕ} (hm : 0 < m) (hp : ∀ g : C, ∀ a : L, ∀ v : V, v ≠ 0 → π g v = a • v → a^m = 1) :
    ∀ g, IsNilpotent (π g - 1) := by
  let D (g : C) := ∑ i ∈ Finset.range m, (π g)^i
  obtain ⟨a,ha⟩ := reg.geo_det 1 m
  simp only [pow_one] at ha
  have hn : G.ε a ≠ 0 := by
    have he : G.ε a = LinearMap.det (D 1) := ha 1
    rw [he]
    intro hz
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change (∑ i ∈ Finset.range m, (π 1)^i) v = 0 at hv
    simp only [map_one,one_pow,
      Finset.sum_const,Finset.card_range] at hv
    rw [← Nat.cast_smul_eq_nsmul L] at hv
    exact (smul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  have hi (g : C) (hg : g.val.eval a ≠ 0) : (π g-1)^finrank L V = 0 := by
    have hinj : Function.Injective (D g) := by
      apply LinearMap.ker_eq_bot.mp
      by_contra hm'
      exact hg ((ha g).trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hm'))
    apply unipotentOfEigen
    intro b v hv he
    have hpow : ∀ k : ℕ, (π g ^ k) v = b^k • v := by
      intro k
      induction k with
      | zero => rw [pow_zero,pow_zero,one_smul,one_apply_eq_self]
      | succ k ih => rw [pow_succ,pow_succ,mul_apply_eq_comp,he,map_smul,ih,smul_smul,mul_comm]
    have hh : (π g - 1) v = 0 := by
      apply hinj
      rw [map_zero,← mul_apply_eq_comp]
      dsimp only [D]
      rw [geom_sum_mul,LinearMap.sub_apply,hpow,hp g b v hv he,one_smul,one_apply_eq_self,sub_self]
    exact smul_left_injective L hv (show b • v = (1:L) • v by rw [← he,one_smul]; exact sub_eq_zero.mp hh)
  intro g
  refine ⟨finrank L V,LinearMap.ext fun v => ?_⟩
  rw [LinearMap.zero_apply]
  apply (Module.forall_dual_apply_eq_zero_iff L _).mp
  intro e
  obtain ⟨c,hc'⟩ := regularDifference reg (finrank L V) v e
  rw [← hc']
  exact hc.generic_eq a hn c (fun b hb => by rw [hc',hi b hb,LinearMap.zero_apply,map_zero]) g

#print axioms powerEigen
end PhaseTwo.Manuscript.Forms.Realization
