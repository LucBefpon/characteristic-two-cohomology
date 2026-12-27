import PhaseTwo.ToralRank
import PhaseTwo.SpanOrbit

/-! # Normalizers for a pair of nested orbits -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K]
  [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Rigidity PhaseTwo.Residual
variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {hs : Function.Surjective π} 
open CharTwo.OrbitLattice Module
variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B}
  {D : M.Flag} {dM : D.Data} {u : D.P ≃ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
  {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}
open PhaseTwo.Interval
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
   {m : M.Point K} {e : M.Hom G}


structure Relative (F : G.Flag) (D : M.Flag) (π : F.P →ₗ[ℤ] CharTwo.Lattice s)
    (ρ : F.P →ₗ[ℤ] D.P) (v : F.P ≃ₗ[ℤ] F.P) (u : D.P ≃ₗ[ℤ] D.P)
    (e : M.Hom G) (n : G.Point K) (m : M.Point K) : Prop where
  nested : Nested π ρ v u
  place : Placement F D e n ρ
  torus : Placed F ρ e D.T
  openM : OpenAt D m
  inv : n⁻¹ = n
  inv' : (e.point m*n)⁻¹ = e.point m*n
  imp : F.Implements (e.point m*n) v.toLinearMap

theorem relative {C : Type} [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Q : AffineGroup K C} {V : Q.Flag} {dQ : V.Data} {α : M.Hom Q} {j : V.P →ₗ[ℤ] F.P}
    {y : G.Point K} {u' : V.P ≃ₗ[ℤ] V.P}
    (red : G.Reductive) (redM : M.Reductive)
    (h : Anti F w n hs) (p : Plus F w n hρ)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (he : FixedEmbedding F n hs e) (b : FixedBase d w e dM ρ)
    (l : Matched d w v n y e α dM dQ ρ j m u u') :
    Relative F D π ρ v u e n m := by
  have hp := placed red redM hn h p he b
  have hi' : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  refine ⟨⟨b.onto,p.injective h,l.restriction,?_,?_⟩,hp,b.placement,l.label.dense,hi',?_,?_⟩
  · intro a
    have hh := he.anti_action l.ambient (w a)
    rwa [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,p.reverse h] at hh
  · intro a
    have hh := u.symm_apply_apply a
    rwa [action_involutive l.label.imp l.label.inv] at hh
  · rw [mul_inv_rev,hi',← map_inv,l.label.inv,(hp.commutes m).eq]
  have hh := l.ambient.mul hn
  have hc : (w.symm.trans v).toLinearMap * w.toLinearMap = v.toLinearMap := by
    apply LinearMap.ext
    intro a
    change v (w.symm (w a)) = v a
    rw [LinearEquiv.symm_apply_apply]
  rwa [hc] at hh

variable {C : Type} [CommRing C] [Algebra K C]

structure OrbitRing (m : M.Point K) (q : B →ₐ[K] C) : Prop where
  onto : Function.Surjective q
  zero : ∀ g, q g = 0 ↔ ∀ b : M.Point K, (b*m*b⁻¹).eval g = 0

theorem orbit_ring (redM : M.Reductive) (x : Null M) (hm : (expPoint redM x).val = m) :
    OrbitRing m (Span.groupRestrict redM x) :=
  ⟨Span.group_surj redM x,fun g => by rw [Span.group_zero,hm]⟩

omit [Algebra.FiniteType K B] [IsAlgClosed K] [CharP K 2] in
theorem OrbitRing.origin {q : B →ₐ[K] C} (h : OrbitRing m q) :
    ∃ g : C →ₐ[K] K, g.comp q = m.eval := by
  have hv : ∀ f, q f = 0 → m.eval f = 0 := by
    intro f hf
    simpa only [one_mul,inv_one,mul_one] using (h.zero f).mp hf 1
  exact ⟨_,AlgHom.liftOfSurjective_comp q h.onto m.eval hv⟩

end
end PhaseTwo.Toral
