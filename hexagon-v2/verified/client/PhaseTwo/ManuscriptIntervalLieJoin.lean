import PhaseTwo.ManuscriptIntervalLieVertex

/-! # Corollary 9.4. Tracking the quotient maps through the rank reduction -/

namespace PhaseTwo.ManuscriptInterval
open _root_.PhaseTwo.Slice
open _root_.PhaseTwo.Interval CharTwo.Extension.OrbitGeometry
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


variable {v : F.P ≃ₗ[ℤ] F.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}
    {k : GroupCoord red x →ₐ[K] K}
variable {x₀ : Null G} {c : GroupCoord red x →ₐ[K] K} {y₀ : G.Point K}
    {v₀ : F.P ≃ₗ[ℤ] F.P} {k₀ : GroupCoord red x₀ →ₐ[K] K}
variable {Lx : Coord x.property →ₐ[K] K} {a : F.P} {p : d.RootGroups}
open CharTwo.Lattice
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hr : Function.Surjective τ}

variable [Algebra.FiniteType K B] {Q : AffineGroup K B} {V : Q.Flag} {dQ : V.Data}
    {j : V.P →ₗ[ℤ] F.P} {z z₀ : Null Q} {redQ : Q.Reductive}
    {u u₀ : V.P ≃ₗ[ℤ] V.P} {t : ℕ} {δ : V.P →ₗ[ℤ] CharTwo.Lattice t}
    {ht : Function.Surjective δ} {b : GroupCoord redQ z →ₐ[K] K}
    {Lz : Coord z.property →ₐ[K] K}

theorem join_squares (red : G.Reductive) (redQ : Q.Reductive)
    (hw : WeylInvolution d w) (hv₀ : WeylInvolution d v₀)
    (hu₀ : WeylInvolution dQ u₀)
    (h : Anti F w n hs) (h₀ : Anti F v₀ y₀ hr) (h₂ : Anti V u₀ (expPoint redQ z₀).val ht)
    (pr : Projected d w dQ j) (hnested : ∀ a, w a = -a → v₀ a = -a)
    (hp : ∀ a, j (u a) = v (j a)) (hp₀ : ∀ a, j (u₀ a) = v₀ (j a))
    (i : (residual (subtorus F.T hr)).Isomorphism (residual (subtorus V.T ht)))
    (hi : ∀ a, i.hom.point ((residualMap (subtorus F.T hr)).point
      ((Hull.torus _ F.T (torus_subcentral F.T hr)).τ a)) =
      (residualMap (subtorus V.T ht)).point
        ((Hull.torus _ V.T (torus_subcentral V.T ht)).τ (pullPoints K j a)))
    (hl : LieSquare x z Lx Lz (p_w d w + r_w w))
    (hq : PairedSquare dQ u₀ u ht Lz) : PairedSquare d v₀ v hr Lx := by
  obtain ⟨E,_,_,_,R,redR,W,dR,k,l,t,p,hz,ho,hm,⟨i',hi'⟩,hl'⟩ := hq
  have p' := compose_projection hw hv₀ pr p hnested hp₀
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨rankQ,_⟩ := root_structure K Q redQ V dQ
  have he : p_w d w + r_w w + (p_w dQ u₀ + r_w u₀) = p_w d v₀ + r_w v₀ := by
    have h₁ := size_formula pr h hw rank.support.signed
    have h₃ := size_formula p h₂ hu₀ rankQ.support.signed
    have h₄ := size_formula p' h₀ hv₀ rank.support.signed
    omega
  refine ⟨E,_,_,_,R,redR,W,dR,j.comp k,l,t,p',hz,ho,?_,⟨iso_comp i i',?_⟩,?_⟩
  · intro a
    rw [LinearMap.comp_apply,hm,hp,LinearMap.comp_apply]
  · intro a
    have hpt : pullPoints K k (pullPoints K j a) = pullPoints K (j.comp k) a := by
      apply character_separates_points
      intro t
      rw [character_pull,character_pull,character_pull]
      rfl
    exact (congrArg i'.hom.point (hi a)).trans
      ((hi' _).trans (congrArg W.T.τ hpt))
  rw [← he]
  exact PolynomialSquare.products hl hl'


end
end PhaseTwo.ManuscriptInterval
