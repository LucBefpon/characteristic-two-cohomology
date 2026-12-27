import PhaseTwo.ManuscriptLateSpinTorusKernel

/-! # Corollaries 12.4 and 12.5, separation on ground points of the Spin group -/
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

theorem kernel_base (h : M.vectorHom z = 1) (p : R →ₐ[K] S) :
    M.vectorHom (Point.extend p z) = 1 := by
  rw [M.natural,h]
  exact map_one p.toRingHom.mapMatrix

theorem kernel_conjugate (h : M.vectorHom z = 1) (y : G.Point R) :
    M.vectorHom (y*z*y⁻¹) = 1 := by
  rw [map_mul,map_mul,h,mul_one,← map_mul,mul_inv_cancel,map_one]

theorem kernel_commutator (h : M.vectorHom z = 1) (y : G.Point R) :
    M.vectorHom (y*z*y⁻¹*z⁻¹) = 1 := by
  rw [map_mul,M.kernel_conjugate h,← h,← map_mul,mul_inv_cancel,map_one,h]

theorem kernel_torus_domain [IsDomain R] (h : M.vectorHom z = 1)
    (ht : z ∈ (F.T.splitMap.hom R).range) : z = 1 := by
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  obtain ⟨u,hu,rfl⟩ := M.torus_kernel_eq h ht
  have he : u = 1 := by
    apply Units.ext
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [sub_eq_add_neg,CharTwo.neg_eq,CharTwo.add_sq,Units.val_one,one_pow]
    have he : (u : R)^2 = 1 := congrArg Units.val hu
    rw [he,CharTwo.add_self_eq_zero]
  rw [he,map_one]

theorem kernel_ground {x : G.Point K} (hx : M.vectorHom x = 1) : x = 1 := by
  let := M.red.domain
  let := Algebra.FiniteType.isNoetherianRing K A
  let u := AffineGroup.base A x
  let z := G.generic * u * G.generic⁻¹ * u⁻¹
  have hu : M.vectorHom u = 1 :=
    M.kernel_base hx (Algebra.ofId K A)
  have hz : M.vectorHom z = 1 := M.kernel_commutator hu G.generic
  have he (t : G.Point K) : Point.extend t.eval z = t*x*t⁻¹*x⁻¹ := by
    unfold z u
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,extend_base,extend_generic]
    rfl
  have hm : Near z G.m := by
    intro a ha
    have hh := he 1
    rw [one_mul,inv_one,mul_one,mul_inv_cancel] at hh
    have hh' := congrArg (fun g : G.Point K => g.eval a) hh
    simp only [Point.extend_eval,Point.one_eval,Algebra.algebraMap_self_apply,(G.mem_m a).mp ha] at hh'
    exact hh'
  have hn : G.m ≠ ⊤ := by
    intro hh
    have h₁ := (G.mem_m 1).mp (show (1:A) ∈ G.m by rw [hh]; exact Submodule.mem_top)
    rw [map_one] at h₁
    exact one_ne_zero h₁
  have h₁ := M.kernel_torus_domain hz
    (M.torus_of_near hz hm (Ideal.iInf_pow_eq_bot_of_isDomain G.m hn))
  apply M.kernel_torus_domain hx
  rw [F.T.splitMap_ground]
  apply Rep.fixed_maximal M.red F.maximal
  intro t
  have hh := he (F.T.τ t)
  rw [h₁,map_one] at hh
  exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hh.symm)).symm

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
