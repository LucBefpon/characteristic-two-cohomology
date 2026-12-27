import PhaseTwo.ManuscriptIntervalGraph
import PhaseTwo.ManuscriptIntervalGroup

/-! # Corollary 9.4. Ordinary and invariant charts from a common parametrization -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Spectrum
open _root_.PhaseTwo.Interval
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


open CharTwo.Extension.OrbitGeometry CharTwo.Extension.Rigidity
variable [Algebra.FiniteType K B] {N : AffineGroup K B}
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {j : N.Hom G} {U : N.Torus F.rank} {S : N.Torus s} {θ : N.Hom N}
    {D : (Hull.scheme (fixed θ)).Flag} {dM : D.Data}
    {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}
    {m : (Hull.scheme (fixed θ)).Point K}
    {u : D.P ≃ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
    {redM : (Hull.scheme (fixed θ)).Reductive} {zM : Null (Hull.scheme (fixed θ))}
    {sep : N.separating} {fac : Factors (fixed θ) S θ}
    [Algebra.FiniteType K (N.rightInvariants S.τ.range)]
    {redQ : (quotientGroup sep fac.central).Reductive} {z : Null (quotientGroup sep fac.central)}
    {k : GroupCoord red x →ₐ[K] K} {ι : Type} [Fintype ι] {a : Frame S} {V : Motion G ι}
    {l₀ : Coordinates a (baseI sep fac.central) ι}
    {φ : G.Involutions →ₐ[K] Piece a (baseI sep fac.central) ι}
    {i : GroupCoord red x →ₐ[K] Piece a (groupProjection redQ z) ι}

theorem restricted (c : CocharacterForm F w π ρ) (red : G.Reductive) (redN : N.Reductive) (d : F.Data) (dM : D.Data)
    (h : Anti F w n hs) (p : Plus F w n hρ)
    (hj : ∀ t, j.point (U.τ t) = F.T.τ t)
    (hθ : j.comp θ = (conjugate n).comp j) (hn : n^2 = 1)
    (tp : TorusPosition F w π U S θ)
    (hp : Toral.Relative F D π ρ v u (j.comp (Hull.incl (fixed θ))) n m)
    (hy : IsConj (expPoint red x).val y) (hv : F.Implements y v.toLinearMap)
    (hm : (expPoint redM zM).val = m) (hu : D.Implements m u.toLinearMap)
    (hz : (expPoint redQ z).val = (fac.map sep).point m)
    (hc : Fintype.card ι = p_w d w) (ha : p_w d w + p_w dM u = p_w d v)
    (hφ : φ.comp (Inversion.restrict G.σ) = l₀.immersion.comp (ambient V j n))
    (hdir : Graph F (j.comp (Hull.incl (fixed θ))) n (fac.map sep) φ
      (baseMap a (baseI sep fac.central) ι))
    (hjet : JetAt φ (mark (baseI_origin sep fac.central) a ι))
    (he : (mark (baseI_origin sep fac.central) a ι).comp φ = k.comp (groupRes red x))
    (ho : OpenAt F y)
    (lab : Label F D (j.comp (Hull.incl (fixed θ))) n y m u) :
    Restricts (groupRes red x) (groupRes redQ z) k (groupOne redQ z) (p_w d w + r_w w) ∧
    Induced c U θ V j n k redM zM := by
  have cι : Fintype.card (ι ⊕ Fin s) = p_w d w + r_w w := by
    rw [Fintype.card_sum,Fintype.card_fin,hc,anti_rank h p.involutive]
  refine ⟨group_diagram hdir hp.place d redM dM (Interval.transfer sep fac)
    hy ho hv hjet he lab hz cι,?_⟩
  let Q := quotientGroup sep fac.central
  let f := baseI sep fac.central
  let g := groupRes redQ z
  let ψ := g.comp f
  have h₀ := baseI_origin sep fac.central
  have hq := Toral.quotient_origin (fac := fac) redQ z
  let := group_domain redQ z
  let := group_finite redQ z
  let : Algebra.FiniteType K Q.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective Q.σ)
  let := piece_type (ι := ι) a f
  let := piece_type (ι := ι) a ψ
  let : IsDomain (Piece a ψ ι) := piece_domain (ι := ι) (d := a) (residual_origin redQ z)
  have hdown : (mark hq a ι).comp (down g a f ι) = mark h₀ a ι :=
    down_mark g h₀ (base_one redQ z)
  obtain ⟨i,hi,hm',hi',hi₁⟩ := hdir.restriction hp.place d redM dM (Interval.transfer sep fac)
    hy ho hv hjet he lab hz (down_surj g (group_model redQ z).onto) hdown
    ⟨baseMap a ψ ι,down_base g⟩ (fun v w => down_lift g v w)
  exact induced c red redN d dM h p hj hθ hn tp hp hy hv hm hu hz hc ha hφ hi hi' hi₁ hm'

end
end PhaseTwo.ManuscriptInterval
