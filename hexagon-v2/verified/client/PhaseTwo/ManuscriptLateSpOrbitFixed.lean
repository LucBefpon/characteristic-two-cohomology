import PhaseTwo.ManuscriptLateSpOrbitPull
import PhaseTwo.ManuscriptLateSpConeAction
import PhaseTwo.ResidualProductSlice

/-! # Corollary 12.4, first-kernel invariants on a symplectic orbit closure -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Minors (gram RankRing frameMap witness Family)
open Pf (select Rect ordinary)
variable {r : ℕ}
open PhaseTwo.Orbit PhaseTwo.Multiplicity
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
attribute [local instance] finite
variable [CharP K 2] [IsAlgClosed K]
variable {C D : Type} [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]

omit [CharP K 2] [IsAlgClosed K] in
theorem presented_iso [Algebra K R]
    (p : R →ₐ[K] C) (hp : Function.Surjective p)
    (q : R →ₐ[K] D) (hq : Function.Surjective q) (h : RingHom.ker p = RingHom.ker q) :
    ∃ e : C ≃ₐ[K] D, e.toAlgHom.comp p = q := by
  let f := AlgHom.liftOfSurjective p hp q h.le
  have he : f.comp p = q := AlgHom.liftOfSurjective_comp _ _ _ _
  refine ⟨AlgEquiv.ofBijective f ⟨?_,?_⟩,he⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    obtain ⟨b,rfl⟩ := hp c
    exact h.ge ((DFunLike.congr_fun he.symm b).trans hc)
  intro d
  obtain ⟨b,rfl⟩ := hq d
  exact ⟨p b,DFunLike.congr_fun he b⟩

variable {x : Null (group K n)} [Algebra K R]
abbrev orbitZ (x : Null (group K n)) := Symplectic.value (orbitMap x)

theorem orbitZ_at (p : GroupCoord (reductive K n) x →ₐ[K] R) :
    (orbitZ x).map p = recovered (points K n R ⟨p.comp (groupProjection (reductive K n) x)⟩).val := by
  have he := onMatrices_apply (⟨p.comp (groupProjection (reductive K n) x)⟩ : (group K n).Point R)
  exact Matrix.ext fun i j => (DFunLike.congr_fun he (MvPolynomial.X (i,j))).trans
    (evalMatrix_X _ i j)

theorem orbitZ_action (p : GroupCoord (reductive K n) x →ₐ[K] R) (g : (group K n).Point R) :
    (orbitZ x).map ((groupAction (reductive K n) x).point p g⁻¹) =
      (points K n R g).val * (orbitZ x).map p * (points K n R g).val.transpose := by
  rcases subsingleton_or_nontrivial R with h|h
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  let a : (group K n).Point R := ⟨p.comp (groupProjection (reductive K n) x)⟩
  have he : (⟨((groupAction (reductive K n) x).point p g⁻¹).comp
      (groupProjection (reductive K n) x)⟩ : (group K n).Point R) = g*a*g⁻¹ := by
    apply Point.ext
    rw [Residual.group_move,inv_inv]
  rw [orbitZ_at,he,map_mul,map_mul,map_inv,Mat.mul,Mat.mul,orbitZ_at]
  conv_lhs => rw [← shifted_recovered (points K n R a).val,shifted_mul,recovered_shifted]

theorem orbitZ_ext {p q : GroupCoord (reductive K n) x →ₐ[K] R}
    (h : (orbitZ x).map p = (orbitZ x).map q) : p = q := by
  have he : p.comp (orbitMap x) = q.comp (orbitMap x) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    exact congrArg (fun Y => Y i j) h
  apply AlgHom.ext
  intro z
  obtain ⟨a,rfl⟩ := orbitMap_onto x z
  exact DFunLike.congr_fun he a

theorem orbitZ_fixed (z : GroupCoord (reductive K n) x) :
    z ∈ Pf.Fixed K (orbitZ x) ↔
      z ∈ (groupAction (reductive K n) x).firstInvariants := by
  let G := group K n
  let X := groupAction (reductive K n) x
  constructor
  · intro h R _ _ p g hg
    have hi : G.InFirst g⁻¹ := (G.firstSubgroup R).inv_mem hg
    apply h R p (X.point p g) (points K n R g⁻¹) ((first_iff _).mp hi)
    simpa only [inv_inv] using orbitZ_action p g⁻¹
  intro h R _ _ p q g hg he
  obtain ⟨u,rfl⟩ := (points K n R).surjective g
  have hi : G.InFirst u⁻¹ := (G.firstSubgroup R).inv_mem ((first_iff _).mpr hg)
  rw [orbitZ_ext (he.trans (orbitZ_action p u).symm)]
  exact h R p u⁻¹ hi

end
end PhaseTwo.ManuscriptLate.Sp
