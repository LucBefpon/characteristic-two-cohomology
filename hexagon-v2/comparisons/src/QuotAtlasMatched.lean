import QuotAtlasAmbient

/-! The paired closure rings identify over their actual pullbacks. The
identification carries the opens and their original marks on all tests. -/
namespace QuotAtlas
open PrimeSpectrum CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.OrbitOpen
open PhaseTwo.Orbit PhaseTwo.Rep
open PhaseTwo.ManuscriptEmbedding (cupMap cup_bijective)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {j : B →ₐ[K] A} {k : C →ₐ[K] A} {e : B ≃ₐ[K] C}

/-- Equality on spectra, including non-closed primes. -/
theorem match_spectrum (he : k.comp e.toAlgHom = j)
    (hi : Set.range (comap j.toRingHom) = locus (charts j))
    (hl : Set.range (comap k.toRingHom) = locus (charts k)) :
    comap e.toAlgHom.toRingHom ⁻¹' locus (charts j) = locus (charts k) := by
  have hr : Function.Injective (comap e.toAlgHom.toRingHom) :=
    (isClosedEmbedding_comap_of_surjective _ _ e.surjective).injective
  rw [←hi,←hl,←he]
  ext p
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,hr hx⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩

def Matched (X : G.AlgebraAction B) (Y : G.AlgebraAction C)
    (j : B →ₐ[K] A) (k : C →ₐ[K] A) (e : B ≃ₐ[K] C) : Prop :=
  k.comp e.toAlgHom = j ∧ X.Equivariant Y e.toAlgHom ∧
  comap e.toAlgHom.toRingHom ⁻¹' locus (charts j) = locus (charts k) ∧
  ∃ φ : ∀ (S : Type) [CommRing S] [Algebra K S], Test K (charts k) S ≃ Test K (charts j) S,
    (∀ {S : Type} [CommRing S] [Algebra K S] q, (φ S q).val = q.val.comp e.toAlgHom) ∧
    (∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (l : S →ₐ[K] T) q, φ T (push l q) = push l (φ S q)) ∧
    (∀ {S : Type} [CommRing S] [Algebra K S] (g : G.Point S) q,
      X.point (φ S q).val g = (Y.point q.val g).comp e.toAlgHom) ∧
    ∀ {S : Type} [CommRing S] [Algebra K S] (g : G.Point S) q, q.val = g.eval.comp k →
      (φ S q).val = g.eval.comp j

theorem match_tests (he : k.comp e.toAlgHom = j) (ha : X.Equivariant Y e.toAlgHom)
    (hi : Set.range (comap j.toRingHom) = locus (charts j))
    (hl : Set.range (comap k.toRingHom) = locus (charts k)) : Matched X Y j k e := by
  have hm := match_spectrum he hi hl
  have hc {S : Type} [CommRing S] [Algebra K S] (p : C →ₐ[K] S) :
      Covers p (charts k) ↔ Covers (p.comp e.toAlgHom) (charts j) := by
    rw [covers_iff,covers_iff,←hm]
    rfl
  let φ (S : Type) [CommRing S] [Algebra K S] : Test K (charts k) S ≃ Test K (charts j) S := {
    toFun p := ⟨_,(hc p.val).mp p.property⟩
    invFun q := ⟨q.val.comp e.symm.toAlgHom,by
      apply (hc _).mpr
      rw [AlgHom.comp_assoc,AlgEquiv.symm_comp]
      exact q.property⟩
    left_inv p := Subtype.ext (AlgHom.ext fun a => congrArg p.val (e.apply_symm_apply a))
    right_inv q := Subtype.ext (AlgHom.ext fun a => congrArg q.val (e.symm_apply_apply a)) }
  refine ⟨he,ha,hm,φ,fun _ => rfl,fun _ _ => rfl,fun g q => (ha q.val g).symm,?_⟩
  intro S _ _ g q hq
  change q.val.comp e.toAlgHom = _
  rw [hq,AlgHom.comp_assoc,he]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem marked_pair (red : G.Reductive) (x : Null G) :
    (groupRoot red x).comp (groupU red x) = (lieRoot red x).comp (lieU red x) := by
  have h := ambient_pull red x
  rw [←restrictionM_pull red (group_model red x),←restrictionM_pull red
    (cone_model red.smooth x.property),AlgHom.comp_assoc,AlgHom.comp_assoc,
    restriction_lie,restriction_group,←AlgHom.comp_assoc,←AlgHom.comp_assoc] at h
  apply AlgHom.ext
  intro v
  obtain ⟨a,rfl⟩ := (cup_bijective red).surjective v
  exact DFunLike.congr_fun h a

theorem first_spectrum [Algebra.FiniteType K B] (red : G.Reductive)
    {F : G.Flag} {D : ℕ} {g : G.Point K} {z : B →ₐ[K] K}
    (r : X.OrbitRow (move X z g) (AlgHom.id K X.firstInvariants) F D) :
    Set.range (comap (firstRoot red X z).toRingHom) = locus (charts (firstRoot red X z)) := by
  let := red.domain
  let := source_finite red r
  exact spectrum_image (root_injective red.smooth (move_eq X z g) r)
    (root_charts red (move_eq X z g) r (firstAction X red.smooth)
      (first_factors X red.smooth) (first_equivariant X red.smooth))

theorem paired_iso {F : G.Flag} (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃! e : Untwist K (lieRing red x) ≃ₐ[K] Untwist K (groupRing red x),
      Matched (firstUntwist (lieAct red x) red.smooth)
        (firstUntwist (groupAction red x) red.smooth) (lieRoot red x) (groupRoot red x) e ∧
      e.toAlgHom.comp (lieU red x) = groupU red x := by
  obtain ⟨e,ha,hv⟩ := equivariant_quotients (lieU_surj red x) (groupU_surj red x)
    (lieU_equiv red x) (groupU_equiv red x) (untwist_ker red x)
  have he : (groupRoot red x).comp e.toAlgHom = lieRoot red x := by
    apply AlgHom.ext
    intro a
    obtain ⟨v,rfl⟩ := lieU_surj red x a
    rw [AlgHom.comp_apply,AlgEquiv.toAlgHom_apply,hv]
    exact DFunLike.congr_fun (marked_pair red x) v
  let := PhaseTwo.Multiplicity.lie_finite red x
  let := PhaseTwo.Multiplicity.group_finite red x
  obtain ⟨_,_,_,rl,_,rg,_⟩ := paired_rows red d x
  have hl := first_spectrum red rl
  have hg := first_spectrum red rg
  refine ⟨e,⟨match_tests he (AlgebraAction.equivariant_of_points
    (G.separating_of_smooth red.smooth) (fun g a => (ha g a).symm))
    hl hg,AlgHom.ext hv⟩,?_⟩
  intro e' h'
  apply AlgEquiv.ext
  intro a
  obtain ⟨v,rfl⟩ := lieU_surj red x a
  exact (DFunLike.congr_fun h'.2 v).trans (hv v).symm

#print axioms marked_pair
#print axioms paired_iso

end
end QuotAtlas
