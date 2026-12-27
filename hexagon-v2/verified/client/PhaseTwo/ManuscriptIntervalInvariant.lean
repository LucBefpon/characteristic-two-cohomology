import PhaseTwo.ManuscriptIntervalDense

/-! # Corollary 9.4. The group invariant spectrum square

The two descended maps agree because their images under the same partial
squaring map have the same graph equation. Injectivity is used on the
smaller residual product.
-/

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



theorem invariant_diagram {c : CocharacterForm F w π ρ}
    {a₀ : Null G} {z₀ : Null (Hull.scheme (fixed θ))} {k₀ : GroupCoord red a₀ →ₐ[K] K}
    {l : ℕ} (hl : Fintype.card ι + a_w w + (s-a_w w) = l)
    (ha : Function.Bijective (groupRes red a₀)) (hz : Function.Bijective (groupRes redM z₀))
    (h₀ : Induced c U θ V j n k₀ redM z₀) (h : Induced c U θ V j n k redM zM) :
    Restricts (cupG red x) (cupG redM zM) (groupMark k) (groupMark (groupOne redM zM)) l := by
  obtain ⟨e,u,σ,he,hu,hs,heσ,h₁⟩ := residual_maps hz zM
  let := group_domain redM zM
  let := (group_properties red x).1
  let := (group_properties red a₀).1
  let := (group_properties redM zM).1
  let := (group_properties redM z₀).1
  let e₀ := AlgEquiv.ofBijective _ (dense_cup ha)
  let := Algebra.FiniteType.of_surjective e₀.symm.toAlgHom e₀.symm.surjective
  obtain ⟨f,hf,_,hgraph⟩ := h₀
  obtain ⟨g,hg,hg',hgraph'⟩ := h
  let p := a_w w
  let q := s-a_w w
  have eq : g.comp (cupG red x) = (push ι p q σ).comp (f.comp e₀.toAlgHom) := by
    have hnat := push_invariant ι p q hs
    have heq := push_graph c U θ V j n hu
    apply AlgHom.ext
    intro v
    obtain ⟨a,ha'⟩ := Inversion.restrict_surjective G.σ (G.evalT (splitting red (G.barExt v)))
    apply OpenProduct.invariantMap_inj ι p q
      (e := (groupRing redM zM).val) Subtype.val_injective
    refine (hgraph' a v ha').trans ?_
    have h₂ := DFunLike.congr_fun hnat (f (cupG red a₀ v))
    refine Eq.trans ?_ h₂.symm
    rw [AlgHom.comp_apply,hgraph a v ha']
    exact (DFunLike.congr_fun heq a).symm
  refine open_product e heσ hl (cupG_surj red x) (cupG_surj redM zM) eq ?_ hg hg'
  rw [h₁]
  exact hf.comp (JetAt.of_equiv e₀ _)

end
end PhaseTwo.ManuscriptInterval
