import QuotAtlasFunctions
import QuotAtlasFinite
import QuotAtlasSmooth

/-!
An abbreviation for the *output* of the construction. It is never an
input to the proof. Homogeneous, represented, global, FiniteCover and the
section rings are the existing release and atlas objects.
-/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.OrbitOpen
open Char2Atlas PrimeSpectrum
noncomputable section
set_option autoImplicit false

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}

def QuotientConclusion (Y : G.AlgebraAction B) (y : B →ₐ[K] K)
    (X : G.AlgebraAction R) (j : R →ₐ[K] A) (n : ℕ) : Prop :=
  let U := charts j
  let W := zariski U
  let i := Y.orbitAt y
  (reduced Y y).ideal = (Y.schemeStabilizer y).ideal.radical ∧
  Function.Injective j ∧ j.range = Y.reducedRight y ∧
  X.Equivariant G.leftRegular j ∧ X.orbitAt (G.ε.comp j) = j ∧
  IsDomain R ∧ IsIntegrallyClosed R ∧ Algebra.FiniteType K R ∧
  (W : Set (PrimeSpectrum R)).Nonempty ∧
  Set.range (comap j.toRingHom) = (W : Set (PrimeSpectrum R)) ∧
  (∃ L : Finset R, (L : Set R) ⊆ U ∧ ∀ {S : Type} [CommRing S] [Algebra K S]
    (p : R →ₐ[K] S), Covers p U ↔ Covers p L) ∧
  (represented K U).Smooth ∧
  ∃ (hc : Covers j U) (m : Homogeneous (reduced Y y) (parameter G hc)),
    let up := parameter G hc
    up.Smooth ∧
    (∀ (P : Target K) (φ : Morphism (groupFunctor G) P),
      (∃! ψ : Morphism (represented K U) P, ψ.comp up = φ) ↔ Invariant (reduced Y y) φ) ∧
    (∀ {S : Type} [CommRing S] [Algebra K S] (g : G.Point S) (p : Test K U S),
      (m.act g p).val = X.point p.val g⁻¹) ∧
    (∃ k : R ≃ₐ[K] global (represented K U), k.toAlgHom = restrictGlobal K U ∧
      (pullGlobal up).comp k.toAlgHom = j ∧
      ∀ (g : G.Point K) a, translateFunction m g (k a) = k (X.act g a)) ∧
    (∀ (E : Type) [Field E] [Algebra K E] [Algebra R E]
      [IsScalarTower K R E] [IsFractionRing R E],
      ∃ (_ : IsDomain R) (hs : (Base.action X E).Invariant ⊤ (W : Set (PrimeSpectrum R)))
        (k : R ≃ₐ[K] Sections K E U),
        k.toAlgHom = (patch K E U).coord ∧
        (∀ a, k a = Sections.comparison E U (restrictGlobal K U a)) ∧
        (∀ (g : G.Point K) a, (Base.action X E).pullTo g (U := W) (V := W)
          (fun _ hp => hs g (Subgroup.mem_top _) hp) (k a) = k (X.act g a)) ∧
        ∀ (g : G.Point K) (v : global (represented K U)),
          Sections.comparison E U (translateFunction m g v) =
            (Base.action X E).pullTo g (U := W) (V := W)
              (fun _ hp => hs g (Subgroup.mem_top _) hp) (Sections.comparison E U v)) ∧
    ∃ (σ : B →ₐ[K] R) (hd : Covers i (charts i)),
      let down := projection Y y hd
      j.comp σ = i ∧ σ.toRingHom.Finite ∧ Local.Squares σ.toRingHom ∧
      Local.UniversalHomeomorphism σ.toRingHom ∧ Y.Equivariant X σ ∧
      Homogeneous (Y.schemeStabilizer y) down ∧
      Set.range (comap i.toRingHom) = locus (charts i) ∧
      comap σ.toRingHom ⁻¹' locus (charts i) = locus U ∧
      ∃ q : Morphism (represented K U) (represented K (charts i)),
        q.comp up = down ∧ FiniteCover q σ (2^n)

variable {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D n : ℕ}
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

set_option maxHeartbeats 800000 in
theorem construct (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    (hr : Module.finrank K (Y.orbitDifferential z).range + n = D) :
    QuotientConclusion Y y (Z.untwist red.smooth hf) (Y.orbitRoot y f red.smooth) n := by
  let := red.domain
  let := source_finite red row
  let := source_domain red row
  let j := Y.orbitRoot y f red.smooth
  have hj : (Z.untwist red.smooth hf).Equivariant G.leftRegular j :=
    root_equivariant red.smooth Z hf he
  have hi := root_injective red.smooth e row
  have hc := root_charts red e row Z hf he
  have m := root_quotient red e row Z hf he
  obtain ⟨L,hL,_,hl⟩ := finite_charts hi hc
  obtain ⟨ht,hs⟩ := root_coordinates red e row Z hf he
  refine ⟨reduced_radical Y y,hi,root_image red.smooth e row,hj,orbit_eq hj,
    source_domain red row,source_normal red row,source_finite red row,open_nonempty hc G,
    spectrum_image hi hc,⟨L,hL,fun p => hl p⟩,?_,hc,m,?_,fun _ φ => m.descends_iff φ,
    fun g p => action_formula hj m g p,ht,?_,ordinary row red.smooth,
    orbit_cover Y y red (original_injective row red.smooth e),?_⟩
  · intro S T _ _ _ _ l
    exact target_smooth red e row Z hf he l
  · intro S T _ _ _ _ l
    exact projection_smooth red e row Z hf he l
  · intro E _ _ _ _ _
    exact ⟨source_domain red row,hs E⟩
  · exact root_finite red e row Z hf he hr

#print axioms construct

end
end QuotAtlas
