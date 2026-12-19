import CharTwo.VertexSubgroupEquations
import CharTwo.VertexRadicalScheme

/-!
# A criterion for the radical using arbitrary systems of subgroup equations

Smoothness is lifting modulo nilpotent ideals, connectedness is the
idempotent criterion on the quotient algebra. Normality, unipotence and
triviality are functorial tests on the zero set. The matrix realization
can be chosen once for the ambient group.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B M : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {D : AffineGroup K B}

theorem LiftsNilpotents.of_equiv (h : LiftsNilpotents K B) (e : A ≃ₐ[K] B) :
    LiftsNilpotents K A := by
  intro R _ _ I hn p
  obtain ⟨q,hq⟩ := h R I hn (p.comp e.symm.toAlgHom)
  refine ⟨q.comp e.toAlgHom,AlgHom.ext fun a => ?_⟩
  exact (DFunLike.congr_fun hq (e a)).trans (congrArg p (e.symm_apply_apply a))

theorem SchemeConnected.of_equiv (h : D.SchemeConnected) (e : A ≃ₐ[K] B) :
    G.SchemeConnected := by
  intro a ha
  have he : IsIdempotentElem (e a) := by
    change e a * e a = e a
    rw [←map_mul,show a*a = a from ha]
  rcases h _ he with hz|ho
  · exact Or.inl (e.injective (hz.trans (map_zero e).symm))
  exact Or.inr (e.injective (ho.trans (map_one e).symm))

/-- The radical test on arbitrary closed subgroup functors in one matrix
realization. No subgroup Hopf structure is supplied in this definition. -/
def Representation.RadicalTest (V : G.Representation M) : Prop :=
  ∀ U : G.SubgroupEquations,
    LiftsNilpotents K (A ⧸ U.ideal) →
    (∀ e : A ⧸ U.ideal, IsIdempotentElem e → e = 0 ∨ e = 1) →
    (∀ (S : Type) [CommRing S] [Algebra K S], (U.points S).Normal) →
    (∀ (S : Type) [CommRing S] [Algebra K S] (x : G.Point S), x ∈ U.points S →
      IsNilpotent (V.onTest S x - 1)) →
    ∀ (S : Type) [CommRing S] [Algebra K S], U.points S = ⊥

theorem SchemeRadical.equations (h : G.SchemeRadical) [Module.Finite K M]
    {V : G.Representation M} (hv : V.MatrixEmbedding) : V.RadicalTest := by
  intro U hs hc hn hu S _ _
  have he : U.incl.SchemeNormal := by
    intro T _ _
    rw [U.range]
    exact hn T
  have hm : U.incl.SchemeUnipotent := by
    refine ⟨M,inferInstance,inferInstance,V,inferInstance,hv,fun T _ _ x => hu T _ ?_⟩
    rw [←U.range]
    exact ⟨x,rfl⟩
  have ht := h U.scheme U.incl U.immersion
    (U.scheme.smooth_iff_lifts_nilpotents.mpr hs) hc he hm
  rw [←U.range]
  apply (Subgroup.eq_bot_iff_forall _).mpr
  rintro _ ⟨x,rfl⟩
  rw [ht S x,map_one]

variable [CharP K 2]

theorem Representation.RadicalTest.scheme {V : G.Representation M} (h : V.RadicalTest) :
    G.SchemeRadical := by
  intro B _ _ D f hf hs hc hn hu
  have hs' := (D.smooth_iff_lifts_nilpotents.mp hs).of_equiv hf.coordinateEquiv
  have hc' := hc.of_equiv (G := hf.equations.scheme) hf.coordinateEquiv
  obtain ⟨N,_,_,W,_,hw,hu⟩ := hu
  have ht := h hf.equations hs' hc' hn (by
    rintro S _ _ _ ⟨x,rfl⟩
    obtain ⟨n,he⟩ := (hw.test_nilpotent_iff _).mp (hu S x)
    exact ⟨2^n,V.test_nilpotent_of_pow _ he⟩)
  intro S _ _ x
  apply hf.injective (S := S)
  rw [map_one]
  exact (Subgroup.eq_bot_iff_forall _).mp (ht S) _ ⟨x,rfl⟩

theorem Representation.MatrixEmbedding.radical_iff [Module.Finite K M]
    {V : G.Representation M} (hv : V.MatrixEmbedding) :
    G.SchemeRadical ↔ V.RadicalTest :=
  ⟨fun h => SchemeRadical.equations h hv,Representation.RadicalTest.scheme⟩

theorem rationalRadical_iff_equations [IsAlgClosed K] [Algebra.FiniteType K A] [IsReduced A]
    [Module.Finite K M] {V : G.Representation M} (hv : V.MatrixEmbedding) :
    Hull.RationalRadical G ↔ V.RadicalTest :=
  (rationalRadical_iff_scheme G).trans hv.radical_iff

end
end CharTwo.AffineGroup
