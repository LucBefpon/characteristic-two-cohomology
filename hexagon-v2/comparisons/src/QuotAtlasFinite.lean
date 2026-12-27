import QuotAtlasSquare
import QuotAtlasAction

/-!
A finite locally free radicial comparison over the ordinary open orbit.
The cover is expressed in the untwist and at the original marked point.
-/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open PrimeSpectrum
noncomputable section
set_option autoImplicit false

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

section
variable [Algebra.FiniteType K R] [IsDomain A] [IsDomain B] [IsDomain R]
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} {σ : B →ₐ[K] R}

theorem finite_cover (hs : j.comp σ = Y.orbitAt y) (sq : Local.Squares σ.toRingHom)
    (hi : Function.Injective (Y.orbitAt y)) (h : Covers (Y.orbitAt y) (charts (Y.orbitAt y)))
    (hj : Function.Injective j) (k : Covers j (charts j)) (inj : Function.Injective σ)
    (he : Y.Equivariant X σ) {n : ℕ} (hn : 0 < n) (hd : Degree.degree σ.toRingHom inj = n) :
    FiniteCover (comparison hs h hj k) σ n := by
  obtain ⟨L,hl,hc⟩ := (compatible_cover y hi inj he).finite
  have ho : (L : Set B) ⊆ charts (Y.orbitAt y) := fun _ ht => (hl ht).1
  refine ⟨fun _ => rfl,fun p => covers_triangle hs sq hi h hj k p,L,ho,
    fun p => subcover hi h ho hc p,fun b hb => ?_⟩
  have ht := (hl hb).1
  refine ⟨finite_chart inj sq hn hd (hl hb).2,ht,fun S _ _ => overChart hs sq hi h hj k ht S,?_,?_⟩
  · intro S T _ _ _ _ p v
    rfl
  intro S _ _ p
  exact chart_square hs sq hi h hj k ht p

end

variable {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D n : ℕ}

set_option maxHeartbeats 650000 in
theorem root_finite (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    (hr : Module.finrank K (Y.orbitDifferential z).range + n = D) :
    let j := Y.orbitRoot y f red.smooth
    let σ := ordinary row red.smooth
    let i := Y.orbitAt y
    let up := parameter G (root_charts red e row Z hf he)
    let down := projection Y y (orbit_cover Y y red (original_injective row red.smooth e))
    (j.comp σ = i) ∧ σ.toRingHom.Finite ∧ Local.Squares σ.toRingHom ∧
    Local.UniversalHomeomorphism σ.toRingHom ∧
    Y.Equivariant (Z.untwist red.smooth hf) σ ∧
    Homogeneous (Y.schemeStabilizer y) down ∧
    Set.range (comap i.toRingHom) = locus (charts i) ∧
    comap σ.toRingHom ⁻¹' locus (charts i) = locus (charts j) ∧
    ∃ q : Morphism (represented K (charts j)) (represented K (charts i)),
      q.comp up = down ∧ FiniteCover q σ (2^n) := by
  intro j σ i up down
  let := red.domain
  let := row.domain
  let := source_domain red row
  let := source_finite red row
  have hi := original_injective row red.smooth e
  have hj := root_injective red.smooth e row
  have hs := ordinary_pull row red.smooth e
  have sq := ordinary_squares row red.smooth
  have h := orbit_cover Y y red hi
  have k := root_charts red e row Z hf he
  have ha : Y.Equivariant (Z.untwist red.smooth hf) σ :=
    ordinary_equivariant row red.smooth Z hf he
  refine ⟨hs,ordinary_finite row red.smooth,sq,ordinary_universal row red.smooth,ha,
    CharTwo.OrbitOpen.quotient Y y red hi,spectrum_image hi h,spectrum_preimage hs sq hi h hj k,
    comparison hs h hj k,?_,finite_cover hs sq hi h hj k (ordinary_injective row red.smooth)
      ha (pow_pos (by decide) n) (ordinary_degree red row hr)⟩
  apply Morphism.ext
  intro S _ _ g
  exact Subtype.ext (congrArg (fun a => g.eval.comp a) hs)

#print axioms finite_cover
#print axioms root_finite

end
end QuotAtlas
