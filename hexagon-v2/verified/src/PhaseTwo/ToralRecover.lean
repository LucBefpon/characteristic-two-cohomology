import PhaseTwo.ToralStrip
import PhaseTwo.ToralIndex
import PhaseTwo.ResidualProductInvariant
import PhaseTwo.ChartReduced

/-! # Recovering the kernel characters on the product chart -/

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
variable {B : Type} [CommRing B] [Algebra K B] {N : AffineGroup K B}
    {U : N.Torus F.rank} {S : N.Torus s} {θ : N.Hom N} {j : N.Hom G}
    {D : (Hull.scheme (fixed θ)).Flag} {dM : D.Data} {m : (Hull.scheme (fixed θ)).Point K}
    {u : D.P ≃ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P} {ρ : F.P →ₗ[ℤ] D.P}
    {c : CocharacterForm F w π ρ}
    {C ι : Type} [CommRing C] [Algebra K C] {q : Hull.Coord (fixed θ) →ₐ[K] C}
open PhaseTwo.Residual.OpenProduct CharTwo.Degree

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K C] [IsDomain C]


variable (d' : FactorUnits c (fixed θ) S)
    (sep : N.separating) (z : TorusPosition F w π U S θ)
    (hj : ∀ t, j.point (U.τ t) = F.T.τ t) (hθ : j.comp θ = (AffineGroup.conjugate n).comp j)
    (hor : OrbitRing m q)
include sep z hj hθ hor

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    [IsDomain C] in
theorem stripped_ne (ι : Type) {f : A} (hf : F.Minor a f) :
    c.substitution U θ q ι (MvPolynomial.C (stripPull j U d' m f)) ≠ 0 := by
  obtain ⟨g,hg⟩ := hor.origin
  intro he
  have hx := congrArg (specialize g (0 : ι → K)
    (1 : Fin (a_w w) → Kˣ) (1 : Fin (s-a_w w) → Kˣ)) he
  rw [map_zero,stripped_chart d' sep z hj hθ,specialize_base,specialize_ta,hg,map_one,
    show (⟨m.eval⟩ : (Hull.scheme (fixed θ)).Point K) = m from rfl,
    slice,map_one,one_mul,mul_one,inv_mul_cancel,inv_one,mul_one,mul_inv_cancel,Point.one_eval,
    Algebra.algebraMap_self_apply,hf.norm] at hx
  exact one_ne_zero hx

variable (red : G.Reductive) (redM : (Hull.scheme (fixed θ)).Reductive)
    (d : F.Data) (dM : D.Data)
    (hp : Relative F D π ρ v u (j.comp (Hull.incl (fixed θ))) n m)
include d' red redM d dM hp

theorem recover_character (ι : Type) [Finite ι] (ha : u (ρ a) = ρ a) :
    Recovered (c.substitution U θ q ι).range
      (word (ta K ι _ _ C) (torusDual c.A (a-v a))).val := by
  obtain ⟨lam,h₁,h₂⟩ := dominant_difference red d a
  have hf := principalMinor_spec red F d _ h₁
  have hg := principalMinor_spec red F d _ h₂
  refine ⟨_,⟨_,rfl⟩,stripped_ne d' sep z hj hθ hor ι hf,?_⟩
  refine ⟨MvPolynomial.C (stripPull j U d' m (principalMinor red F d _ h₂)),?_⟩
  let := OpenProduct.domain ι (a_w w) (s-a_w w) C
  let := OpenProduct.finite_type K ι (a_w w) (s-a_w w) C
  symm
  apply sub_eq_zero.mp
  apply Chart.detects (K := K)
  intro p
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  rw [map_sub,map_mul,stripped_chart d' sep z hj hθ,stripped_chart d' sep z hj hθ]
  apply sub_eq_zero.mpr
  have hw := congrArg Units.val (word_natural p (ta K ι _ _ C) (torusDual c.A (a-v a)))
  rw [← character_push] at hw
  exact (congrArg (· * _) hw).trans
    (hp.ratio red redM dM hor ha h₁ h₂ hf hg _ (p.comp (OpenProduct.base K ι _ _ C)))

theorem known_kernel (ι : Type) [Finite ι] :
    Known (c.substitution U θ q ι).range (ta K ι _ _ C) (LinearMap.range (recordMap c v)) := by
  intro x hx
  obtain ⟨a,ha,he⟩ := recordMap_rep c hp.nested hx
  exact ⟨_,he,recover_character d' sep z hj hθ hor red redM (d := d) (dM := dM) hp ι ha⟩

end
end PhaseTwo.Toral
