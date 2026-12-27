import PhaseTwo.ToralEstimate
import PhaseTwo.ResidualProduct

/-! # Recovering the global graph from its discriminant open -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {N : AffineGroup K B} {ι : Type}
variable {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P} {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r} {U : N.Torus F.rank} {S : N.Torus s} {θ : N.Hom N}
    {c : CocharacterForm F w π ρ}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    {sep : N.separating} {fac : Factors (fixed θ) S θ}
    [Algebra.FiniteType K (N.rightInvariants S.τ.range)]
    {redQ : (quotientGroup sep fac.central).Reductive} {z : Null (quotientGroup sep fac.central)}
    {redM : (Hull.scheme (fixed θ)).Reductive} {zM : Null (Hull.scheme (fixed θ))}
variable [Algebra.FiniteType K A] {red : G.Reductive} {x : Null G}
    {j : N.Hom G} {n : G.Point K} {v : Motion G ι} {a : Frame S}
    {l₀ : Coordinates a (baseI sep fac.central) ι}
    {l : Coordinates a (groupProjection redQ z) ι}
    {φ : G.Involutions →ₐ[K] Piece a (baseI sep fac.central) ι}
    {i : GroupCoord red x →ₐ[K] Piece a (groupProjection redQ z) ι}
    {d : OpenProduct ι (a_w w) (s-a_w w) (GroupCoord redM zM)}
    {f : Piece a (groupProjection redQ z) ι →ₐ[K] Localization.Away d}


omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] [Algebra.FiniteType K A] in
theorem lift_away {t : C} [IsDomain C] [IsDomain (Localization.Away t)]
    {q : A →ₐ[K] B} (hq : Function.Surjective q) (g : A →ₐ[K] C)
    (h : B →ₐ[K] Localization.Away t) (he : h.comp q = (loc K t).comp g) :
    ∃ u : B →ₐ[K] C, u.comp q = g ∧ (loc K t).comp u = h := by
  have hk : ∀ a, q a = 0 → g a = 0 := by
    intro b hb
    apply loc_inj K t
    rw [← AlgHom.comp_apply,← he,AlgHom.comp_apply,hb,map_zero,map_zero]
  let u := AlgHom.liftOfSurjective q hq g hk
  have hu : u.comp q = g := AlgHom.liftOfSurjective_comp q hq g hk
  refine ⟨u,hu,AlgHom.ext fun b => ?_⟩
  obtain ⟨a,rfl⟩ := hq b
  exact DFunLike.congr_fun (show ((loc K t).comp u).comp q = h.comp q by
    rw [AlgHom.comp_assoc,hu,he]) a

variable (hφ : φ.comp (Inversion.restrict G.σ) = l₀.immersion.comp (ambient v j n))
    (hi : i.comp (groupRes red x) = (down (groupRes redQ z) a (baseI sep fac.central) ι).comp φ)
    (hf : f.comp l.immersion = (loc K d).comp
      (parcel (c.chartValue U θ (groupProjection redM zM) ι)
        (OpenProduct.outer K ι _ _ _) (OpenProduct.outer K ι _ _ _)))
include hφ hi hf

theorem graph_agrees :
    (f.comp i).comp (groupProjection red x) =
      (loc K d).comp (c.graphValue U θ (groupProjection redM zM) v j n).eval := by
  let k : Piece a (baseI sep fac.central) ι →ₐ[K] Piece a (groupProjection redQ z) ι :=
    down (groupRes redQ z) a (baseI sep fac.central) ι
  have h₁ : i.comp (groupRes red x) = k.comp φ := hi
  have h₂ : k.comp l₀.immersion = l.immersion := down_immersion (groupRes redQ z) l₀ l
  change (f.comp i).comp ((groupRes red x).comp (Inversion.restrict G.σ)) = _
  rw [AlgHom.comp_assoc,← AlgHom.comp_assoc i,h₁,AlgHom.comp_assoc k φ,hφ,
    ← AlgHom.comp_assoc k,h₂,
    ← AlgHom.comp_assoc f,hf,AlgHom.comp_assoc,ambient_at]

variable [IsDomain (Localization.Away d)]

theorem graph_lift :
    ∃ u : GroupCoord red x →ₐ[K] OpenProduct ι (a_w w) (s-a_w w) (GroupCoord redM zM),
      u.comp (groupProjection red x) =
        (c.graphValue U θ (groupProjection redM zM) v j n).eval ∧ (loc K d).comp u = f.comp i := by
  let := group_domain redM zM
  let := OpenProduct.domain ι (a_w w) (s-a_w w) (GroupCoord redM zM)
  exact lift_away (groupProjection_surj red x) _ _ (graph_agrees (fac := fac) hφ hi hf)

theorem comparison_invariants (tp : TorusPosition F w π U S θ)
    (hθ : j.comp θ = (conjugate n).comp j) (hn : n^2 = 1) (b : groupRing red x) :
    f (i b.val) ∈ ((loc K d).comp
      (OpenProduct.invariantMap ι (a_w w) (s-a_w w) (groupRing redM zM).val)).range := by
  obtain ⟨u,hu,he⟩ := graph_lift (fac := fac) hφ hi hf
  obtain ⟨y,hy⟩ := c.invariant_range sep tp fac hθ hn v redM zM u hu b
  exact ⟨y,(congrArg (loc K d) hy).trans (DFunLike.congr_fun he _)⟩

end
end PhaseTwo.Toral
