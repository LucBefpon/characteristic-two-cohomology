import PhaseTwo.ManuscriptOrbitTranslationAction
import PhaseTwo.ManuscriptOrbitTranslationFlat
import PhaseTwo.RepGood

/-!
# The normalized group orbit torsor

The projected representative downstairs need only be the projection
of the chosen representative upstairs. The latter can be any
conjugate of the open normalizer representative.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}

open CharTwo.OrbitOpen
variable {P : Type} [CommRing P] [Algebra K P] [IsAlgClosed K]
    {L : Subalgebra K A} {φ : A →ₐ[K] L} {f : P →ₐ[K] L}

/-- The translation action and the difference in a fiber are both
represented by their test-algebra points. Uniqueness refers to the
lift on the specified affine scheme, including on the normalization. -/
structure Torsor (π : Y.Hom G) (F : Y.Flag) (w : F.P ≃ₗ[ℤ] F.P)
    (φ : A →ₐ[K] L) (f : P →ₐ[K] L) : Prop where
  finite : f.toRingHom.Finite
  fppf : Fppf f.toRingHom
  translate : ∀ {R : Type} [CommRing R] [Algebra K R] (x : L →ₐ[K] R) (t : Y.Point R),
    t ∈ minus π F w R →
      ∃! y : L →ₐ[K] R, value Y φ y = t * value Y φ x ∧ y.comp f = x.comp f
  transit : ∀ {R : Type} [CommRing R] [Algebra K R] (x y : L →ₐ[K] R),
    y.comp f = x.comp f →
      ∃! t : Y.Point R, t ∈ minus π F w R ∧ value Y φ y = t * value Y φ x

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {x : Null G} {y : Null Y}

theorem torsor [IsNoetherianRing P] (red : G.Reductive) (redY : Y.Reductive)
    (hπ : CentralIsogeny π) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (hc : IsConj (expPoint redY y).val n)
    (he : π.point (expPoint redY y).val = (expPoint red x).val)
    (hφ : ∀ b, (φ b).val = fromOrbit redY y b) (hle : L ≤ orbit_normal redY y)
    (hf : Function.Injective f)
    (him : ∀ a : L, Fixed (fiber red π x).incl a.val ↔ a ∈ f.range)
    (hp : ∀ m : Average (fiber red π x).scheme
      (shift (fiber red π x).incl (expPoint redY y).val), ∀ a : L,
      project (fiber red π x).incl m.μ a.val ∈ L) :
    Torsor π F w φ f := by
  have h := central_fiber red hπ x he
  obtain ⟨m⟩ := h.average redY (expPoint redY y).property
  have hf' (c : P) : Fixed (fiber red π x).incl (f c).val :=
    (him _).mpr ⟨c,rfl⟩
  have hp' (a : L) : ∃ c, (f c).val = project (fiber red π x).incl m.μ a.val := by
    obtain ⟨c,hc⟩ := (him ⟨_,hp m a⟩).mp (h.fixed m (hle a.property))
    exact ⟨c,congrArg Subtype.val hc⟩
  obtain ⟨e,hu⟩ := h.diagram m hφ hle hf' hp'
  obtain ⟨ht,hff⟩ := e.fppf hf hu
  refine ⟨ht,hff,fun a t ht => e.translate a t
    ((minus_ideal red redY hπ d hn hi ho hc he t).mp ht),?_⟩
  intro R _ _ a b hab
  simpa only [minus_ideal red redY hπ d hn hi ho hc he] using e.transit a b hab

def ambient (redY : Y.Reductive) (y : Null Y) : A →ₐ[K] orbit_normal redY y :=
  (fromOrbit redY y).codRestrict _ (fromOrbit_mem redY y)

theorem normalized_torsor (red : G.Reductive) (redY : Y.Reductive)
    (hπ : CentralIsogeny π) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (hc : IsConj (expPoint redY y).val n)
    (he : π.point (expPoint redY y).val = (expPoint red x).val) :
    Torsor π F w (ambient redY y) (inclusion red redY π x y he) := by
  let := orbit_normal_finite red x
  let := Algebra.FiniteType.isNoetherianRing K (orbit_normal red x)
  apply torsor red redY hπ d hn hi ho hc he (fun _ => rfl) le_rfl
    (inclusion_injective red redY hπ x y he)
  · intro a
    rw [fixed_iff red hπ x]
    exact ⟨fun ⟨c,hc⟩ => ⟨c,Subtype.ext hc⟩,
      fun ⟨c,hc⟩ => ⟨c,congrArg Subtype.val hc⟩⟩
  intro m a
  obtain ⟨c,hc⟩ := (fixed_iff red hπ x _).mp
    ((central_fiber red hπ x he).fixed m a.property)
  rw [← hc]
  exact (inclusion red redY π x y he c).property

end PhaseTwo.ManuscriptOrbit.Translation
