import PhaseTwo.IntervalMeet
import PhaseTwo.BranchOrbit
import PhaseTwo.ChartVertical

/-!
# The chart restricts to the entire larger closure

The surjection to the restricted product is paired with its lifting
property on geometric points. The residual open label gives dominance,
and the strong F-regular intermediate ring gives the integral germ
argument needed for étaleness.
-/
namespace PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {D : M.Flag} {dM : D.Data}
    {e : M.Hom G} {ρ : F.P →ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
    {m m' : M.Point K} {u : D.P ≃ₗ[ℤ] D.P}

variable [Algebra.FiniteType K C] {Q : AffineGroup K C} {α : M.Hom Q}
    {redM : M.Reductive} {redQ : Q.Reductive} {z : Null Q}

variable {P : Type} [CommRing P] [Algebra K P] [Algebra.FiniteType K P]
    {φ : G.Involutions →ₐ[K] P} {b : Q.Involutions →ₐ[K] P} {o : P →ₐ[K] K}
    {p : GroupCoord red x →ₐ[K] K}

variable {R : Type} [CommRing R] [Algebra K R] [Algebra.FiniteType K R] [IsDomain R]
    {g : P →ₐ[K] R} {k : R →ₐ[K] K}

theorem Graph.restriction (hg : Graph F e n α φ b) (h : Placement F D e n ρ)
    (d : F.Data) (redM : M.Reductive) (dM : D.Data) (ht : Transfer α)
    (hy : IsConj (expPoint red x).val y) (ho : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (hφ : JetAt φ o) (he : o.comp φ = p.comp (groupRes red x))
    (l : Label F D e n y m u) (hz : (expPoint redQ z).val = α.point m)
    (hs : Function.Surjective g) (hk : k.comp g = o)
    (hr : ∃ c : GroupCoord redQ z →ₐ[K] R, g.comp b = c.comp (groupRes redQ z))
    (hl : ∀ (v : P →ₐ[K] K) (q : GroupCoord redQ z →ₐ[K] K),
      v.comp b = q.comp (groupRes redQ z) → ∃ w : R →ₐ[K] K, w.comp g = v) :
    ∃ i : GroupCoord red x →ₐ[K] R, i.comp (groupRes red x) = g.comp φ ∧
      k.comp i = p ∧ Function.Injective i ∧ JetAt i k := by
  let := group_domain red x
  let := group_finite red x
  have hp := (group_model red x).onto
  have h₂ := hy.trans l.upper.conj
  obtain ⟨c,hc⟩ := hr
  have hker : RingHom.ker (groupRes red x) ≤ RingHom.ker (g.comp φ) := by
    intro f hf
    apply detects (K := K)
    intro r
    have hv' : (r.comp g).comp b = (r.comp c).comp (groupRes redQ z) := by
      rw [AlgHom.comp_assoc,hc,AlgHom.comp_assoc]
    obtain ⟨w,hw⟩ := hg.lands h ht hz h₂ (r.comp g) hv'
    exact (DFunLike.congr_fun hw f).trans (by rw [AlgHom.comp_apply,RingHom.mem_ker.mp hf,map_zero])
  let i := AlgHom.liftOfSurjective (groupRes red x) hp (g.comp φ) hker
  have hi : i.comp (groupRes red x) = g.comp φ :=
    AlgHom.liftOfSurjective_comp _ _ _ _
  have hki : k.comp i = p := by
    apply AlgHom.ext
    intro a
    obtain ⟨f,rfl⟩ := hp a
    exact DFunLike.congr_fun (show (k.comp i).comp (groupRes red x) = p.comp (groupRes red x) by
      rw [AlgHom.comp_assoc,hi,← AlgHom.comp_assoc,hk,he]) f
  have hinj : Function.Injective i := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    by_contra hn
    obtain ⟨v,w,q,hv',hq,ha'⟩ := hg.sweeps h d redM dM hy ho hv hφ he l hz hn
    obtain ⟨t,ht⟩ := hl v q hq
    have hw : t.comp i = w := by
      apply AlgHom.ext
      intro r
      obtain ⟨f,rfl⟩ := hp r
      exact DFunLike.congr_fun (show (t.comp i).comp (groupRes red x) =
          w.comp (groupRes red x) by rw [AlgHom.comp_assoc,hi,← AlgHom.comp_assoc,ht,hv']) f
    exact ha' (by rw [← hw,AlgHom.comp_apply,ha,map_zero])
  exact ⟨i,hi,hki,hinj,Branch.jet_restrict_of_injective (by rwa [hk]) hi.symm hp hs hinj
    (Branch.group_detects red x)⟩

end
end PhaseTwo.Interval
