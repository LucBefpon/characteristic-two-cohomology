import PhaseTwo.RepLieData
import CharTwo.LocalRootSeries

/-!
# First-order effect of an arbitrary root motion
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}

open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {y : G.lie} {hy : G.rsq y = 0}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [Infinite K] {F : G.Flag} {a : F.P} (p : F.Parameter a)
    {c : (R →ₐ[K] K) → K} {dc : ι → K}


omit [CharP K 2] [Infinite K] in
theorem DAt.power_zero (h : DAt v c dc) (hz : c x = 0) (n : ℕ) :
    DAt v (fun z => c z ^ n) (fun i => if n = 1 then dc i else 0) := by
  induction n with
  | zero => simpa only [pow_zero,zero_ne_one,ite_false] using DAt.const v (1 : K)
  | succ n ih =>
    cases n with
    | zero => simpa only [zero_add,pow_one,ite_true] using h
    | succ n =>
      refine (ih.smul h).congr (fun z => (pow_succ _ _).symm) (fun i => ?_)
      rw [hz,zero_pow (Nat.succ_ne_zero _),zero_smul,smul_zero,add_zero,
        ite_eq_right (by omega : n+1+1 ≠ 1)]

theorem DAt.parameter_const (hc : DAt v c dc) (hz : c x = 0) (b : G.lie) :
    DAt v (fun z => localAd (p.u (c z)) b)
      (fun i => dc i • G.model.ad b p.vector) := by
  obtain ⟨N,hN,hp⟩ := p.expansion b
  have h (n : ℕ) := (hc.power_zero hz n).smul (DAt.const v (p.term b n))
  refine (DAt.sum (Finset.range N) (fun n _ => h n)).congr (fun z => (hp _).symm) (fun i => ?_)
  simp only [smul_zero,zero_add,ite_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_range,ite_eq_left (by omega : 1 < N),p.term_one]

theorem DAt.parameter {f : (R →ₐ[K] K) → G.lie} {df : ι → G.lie}
    (hc : DAt v c dc) (hz : c x = 0) (hf : DAt v f df) :
    DAt v (fun z => localAd (p.u (c z)) (f z))
      (fun i => dc i • G.model.ad (f x) p.vector + df i) := by
  let b := G.lieBasis
  have h (j) := (hf.lin (b.coord j)).smul (hc.parameter_const p hz (b j))
  refine (DAt.sum Finset.univ (fun j _ => h j)).congr (fun z => ?_) (fun i => ?_)
  · simpa only [map_sum,map_smul,Module.Basis.coord_apply]
      using congrArg (localAd (p.u (c z))) (b.sum_repr (f z))
  simp only [hz,p.zero,localAd_one,Finset.sum_add_distrib]
  congr 1
  · calc
      _ = dc i • G.model.ad p.vector (f x) := by
        have h₁ := congrArg (fun t => dc i • G.model.ad p.vector t) (b.sum_repr (f x))
        simp only [map_sum,map_smul,Finset.smul_sum,← Module.Basis.coord_apply] at h₁
        refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) h₁
        rw [smul_comm,G.model.ad_symm]
      _ = _ := by rw [G.model.ad_symm]
  exact b.sum_repr (df i)


end PhaseTwo.Rep
