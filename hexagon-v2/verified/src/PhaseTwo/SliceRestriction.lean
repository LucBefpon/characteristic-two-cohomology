import PhaseTwo.SliceHead
import CharTwo.LocalCascadeMap

/-!
# The residual moving system is the perpendicular subsystem of the original one
-/
namespace PhaseTwo.Slice
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w v : F.P ≃ₗ[ℤ] F.P} {a b c : F.P} {n y : G.Point K}
open CharTwo.Extension.OrbitGeometry
variable {L : AffineGroup K B} {D : L.Flag} {dL : D.Data}
    {ι : L.Hom G} {e : D.P ≃ₗ[ℤ] F.P}

variable {E : Type} [CommRing E] [Algebra K E] {Q : AffineGroup K C}
    {R : AffineGroup K E} {V : Q.Flag} {W : R.Flag} {dQ : V.Data} {dR : W.Data}
    {j : V.P →ₗ[ℤ] F.P} {ιR : R.Hom Q} {ε : W.P ≃ₗ[ℤ] V.P} {u : V.P ≃ₗ[ℤ] V.P}

theorem reflection_fixed (ha : a ∈ d.roots) (x : F.P) :
    reflEquiv d a ha x = x ↔ Lattice.pair x (d.coroot a) = 0 := by
  rw [refl_apply,sub_eq_self,smul_eq_zero,or_iff_left ((d.positive _).mp ha).1]

variable [IsAlgClosed K]

theorem perpendicular (z : First d w a) (b : RootPosition d ι dL e w)
    (pr : Projected d (reflEquiv d a z.root) dQ j)
    (hu : ∀ t, j (u t) = w (j t)) (r : RootPosition dQ ιR dR ε u) :
    ∃ i : W.P →ₗ[ℤ] D.P, (∀ c, e (i c) = j (ε c)) ∧
      Restriction dR.coroot dL.coroot dR.roots (dL.perp dL.roots (e.symm a)) i := by
  let i := e.symm.toLinearMap.comp (j.comp ε.toLinearMap)
  have he (c) : e (i c) = j (ε c) := e.apply_symm_apply _
  have h₀ : e.symm a ∈ dL.roots :=
    (b.positive _).mpr (by rw [e.apply_symm_apply];exact ⟨z.root,z.neg⟩)
  have h₁ (t : D.P) : t ∈ dL.perp dL.roots (e.symm a) ↔
      (e t ∈ d.roots ∧ w (e t) = -e t) ∧ e t ∈ LinearMap.range j := by
    rw [perp,Finset.mem_filter,b.positive,← levi_pair b h₀ t,e.apply_symm_apply,
      pr.image,reflection_fixed]
  have h₂ (c : W.P) : c ∈ dR.roots ↔ i c ∈ dL.roots := by
    rw [r.positive,b.positive,he,pr.positive,← pr.injective.eq_iff (a := u (ε c))
      (b := -ε c),hu,map_neg]
  refine ⟨i,he,?_,(e.symm.injective.comp (pr.injective.comp ε.injective)).injOn,?_⟩
  · ext t
    rw [Finset.mem_image,h₁]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨(b.positive _).mp ((h₂ c).mp hc),_,(he c).symm⟩
    rintro ⟨hc,t',ht'⟩
    obtain ⟨c,rfl⟩ := ε.surjective t'
    have hc' : i c = t := e.injective ((he c).trans ht')
    exact ⟨c,(h₂ c).mpr (by rw [hc']; exact (b.positive _).mpr hc),hc'⟩
  intro x _ y hy
  rw [← levi_pair b ((h₂ y).mp hy),he,he,← pr.pair _ ((r.positive _).mp hy).1,levi_pair r hy]

variable [Algebra.FiniteType K E] [CharP K 2]

theorem cascade_restriction (redR : R.Reductive) {S : Finset D.P}
    {i : W.P →ₗ[ℤ] D.P} (r : Restriction dR.coroot dL.coroot dR.roots S i)
    {Z : Finset D.P} (hZ : Cascade dL.coroot S Z) :
    dR.cascade.image i = Z := by
  obtain ⟨rank,_⟩ := root_structure K R redR W dR
  obtain ⟨Z',hZ',he,_⟩ := r.cascade hZ
  have hh := rank.support.component_cascade.unique
    ((rank.support.subsystem.cascade_iff rank.support.positive).mp hZ')
  rwa [hh]

end
end PhaseTwo.Slice
