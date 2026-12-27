import PhaseTwo.ManuscriptLateSpinFirstOrder
import PhaseTwo.ManuscriptLateSpKernel

/-! # Corollaries 12.4 and 12.5, the formal kernel centralizes the torus -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

open Minors (Letter)
open CharTwo.ExtensionA204.ConcreteExamples
variable {r : ℕ} {p : Pf.Mat n K} {w : SO.Vec n K}
open CharTwo.AstraSprint.Lines
open Spin (parameter Cover equation)
open SO (RankPoint Locus locusIdeal)
open Pf (Polys evaluation)
open SO (Index Tail)
open Algebra.TensorProduct
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
open scoped TensorProduct
variable {z y' : G.Point R} {I J : Ideal R}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem near_iff : Near z I ↔ Point.extend (Ideal.Quotient.mkₐ K I) z = 1 := by
  constructor
  · intro h
    apply Sp.one_of_vanish
    exact fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (h a ha)
  intro h a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (Point.extend (Ideal.Quotient.mkₐ K I) z).eval a = 0
  rw [h,Point.one_eval,(G.mem_m a).mp ha,map_zero]

theorem improve (h : M.vectorHom z = 1) (hi : Near z I) (hj : Near z J)
    (hp : M.minor ∈ good z (I*J)) : Near z (I*J) := by
  intro a ha
  have he : G.jetCovector a ∈ (good z (I*J)).map G.jetCovector := by
    rw [M.jets h hp]
    exact Submodule.mem_top
  obtain ⟨b,hb,hba⟩ := Submodule.mem_map.mp he
  have ht := G.m.sub_mem ha (G.centered_mem b)
  have hu : a - G.centered b ∈ G.m * G.m := by
    rw [← pow_two]
    exact (G.jetCovector_ker (by rwa [pow_one])).mp (by rw [map_sub,jetCovector_centered,hba,sub_self])
  have hv : z.eval (a - G.centered b) ∈ I * J := by
    generalize a - G.centered b = c at hu ⊢
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro u hu v hv
      rw [map_mul]
      exact Ideal.mul_mem_mul (hi _ hu) (hj _ hv)
    intro u v hu hv
    rw [map_add]
    exact Ideal.add_mem _ hu hv
  rw [centered_apply,map_sub,map_sub,AlgHom.commutes,← Point.one_eval] at hv
  change z.eval b - (1 : G.Point R).eval b ∈ I*J at hb
  simpa only [sub_add_cancel] using Ideal.add_mem _ hv hb

theorem all_powers (h : M.vectorHom z = 1) (hi : Near z I) (u : TorusPoints K F.rank) :
    ∀ m : ℕ, Near (AffineGroup.base R (F.T.τ u) * z *
      (AffineGroup.base R (F.T.τ u))⁻¹ * z⁻¹) (I^m) := by
  let a := AffineGroup.base R (F.T.τ u)
  let c := a*z*a⁻¹*z⁻¹
  have hc : M.vectorHom c = 1 := by
    unfold c
    rw [map_mul,map_mul,map_mul,h,mul_one,← map_mul,mul_inv_cancel,map_one,
      ← show M.vectorHom z = 1 from h,← map_mul,mul_inv_cancel,map_one,h]
  have hx : Near c I := by
    apply near_iff.mpr
    unfold c
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,near_iff.mp hi,mul_one,mul_inv_cancel,inv_one,mul_one]
  intro m
  induction m with
  | zero => intro x _; rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
  | succ m ih =>
    rw [pow_succ]
    apply M.improve hc ih hx
    have hcg := ih.product hi M.minor
    rw [show c * z = a*z*a⁻¹ by unfold c; group,show (a*z*a⁻¹).eval M.minor =
      z.eval M.minor from M.conjugate_minor u z,sub_self,zero_sub,add_comm,← sub_eq_add_neg] at hcg
    change c.eval M.minor - (1 : G.Point R).eval M.minor ∈ I^m * I
    rw [← neg_sub]
    exact (I^m * I).neg_mem hcg

theorem torus_of_near (h : M.vectorHom z = 1) (hi : Near z I)
    (hj : ⨅ m : ℕ, I^m = ⊥) : z ∈ (F.T.splitMap.hom R).range := by
  apply Rep.centralizer_torus M.red F.maximal
  intro u
  symm
  apply mul_inv_eq_iff_eq_mul.mp
  apply mul_inv_eq_one.mp
  apply Sp.one_of_vanish
  intro a ha
  have hm := Ideal.mem_iInf.mpr fun m => M.all_powers h hi u m a ha
  rwa [hj,Ideal.mem_bot] at hm

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
