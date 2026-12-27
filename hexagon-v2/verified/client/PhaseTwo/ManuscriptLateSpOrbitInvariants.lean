import PhaseTwo.ManuscriptLateSpOrbitKernels
import PhaseTwo.OrbitFace

/-! # Corollary 12.4, singularities of the Pfaffian presentations

For the two presentations identify the underlying ring with first-kernel
invariants on the corresponding symplectic orbit closure. No assertion
about the orthogonal group action enters this comparison.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Minors (gram RankRing frameMap witness Family)
open Pf (select Rect ordinary)
variable {r : ℕ}
open PhaseTwo.Orbit PhaseTwo.Multiplicity
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
attribute [local instance] finite
variable [CharP K 2] [IsAlgClosed K]
open Pf (pointP alternating AltRing Alternating)
attribute [local instance] Pf.alt_domain Pf.alt_char
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields PhaseTwo.Clauses
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable {C : Type} [CommRing C] [Algebra K C] {alt : Bool}

theorem fixed_transport {x : Null (group K n)}
    (e : C ≃ₐ[K] GroupCoord (reductive K n) x) {Z : M n C}
    (he : Z.map e = orbitZ x) (z : C) :
    z ∈ Pf.Fixed K Z ↔ e z ∈ (groupAction (reductive K n) x).firstInvariants := by
  rw [← orbitZ_fixed,← he]
  constructor
  · intro h S _ _ p q g hg hm
    exact h S (p.comp e.toAlgHom) (q.comp e.toAlgHom) g hg hm
  intro h S _ _ p q g hg hm
  have hd (u : C →ₐ[K] S) : (Z.map e).map (u.comp e.symm.toAlgHom) = Z.map u := by
    ext i j
    change u (e.symm (e (Z i j))) = _
    rw [e.symm_apply_apply]
    rfl
  have hh := h S (p.comp e.symm.toAlgHom) (q.comp e.symm.toAlgHom) g hg
    (by rw [hd,hd]; exact hm)
  change q (e.symm (e z)) = p (e.symm (e z)) at hh
  rwa [e.symm_apply_apply] at hh

theorem invariants_of_presentation {x : Null (group K n)}
    (e : C ≃ₐ[K] GroupCoord (reductive K n) x) {Z : M n C}
    (he : Z.map e = orbitZ x) (p : Pf.Polys K n →ₐ[K] C)
    (hk : RingHom.ker p.toRingHom = Pf.rankIdeal K n r alt) (hp : p.range = Pf.Fixed K Z) :
    Nonempty (Pf.RankRing K n r alt ≃ₐ[K] (groupAction (reductive K n) x).firstInvariants) := by
  let B := (groupAction (reductive K n) x).firstInvariants
  let φ := (e.toAlgHom.comp p).codRestrict B fun a =>
    (fixed_transport e he _).mp (by rw [← hp]; exact ⟨a,rfl⟩)
  have hφ : Function.Surjective φ := by
    rintro ⟨y,hy⟩
    have hx : e.symm y ∈ p.range := by
      rw [hp,fixed_transport e he,e.apply_symm_apply]
      exact hy
    obtain ⟨a,ha⟩ := hx
    exact ⟨a,Subtype.ext ((congrArg e ha).trans (e.apply_symm_apply _))⟩
  have h : RingHom.ker (Pf.proj K n r alt) = RingHom.ker φ := by
    ext a
    change Ideal.Quotient.mk _ a = 0 ↔ φ a = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,← hk]
    change p a = 0 ↔ φ a = 0
    rw [Subtype.ext_iff]
    change p a = 0 ↔ e (p a) = 0
    rw [map_eq_zero_iff e e.injective]
  obtain ⟨u,_⟩ := presented_iso _ (Ideal.Quotient.mkₐ_surjective K _) _ hφ h
  exact ⟨u⟩

theorem invariant_model (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ) (alt : Bool) :
    ∃ x : Null (group K n),
      Nonempty (Pf.RankRing K n r alt ≃ₐ[K] (groupAction (reductive K n) x).firstInvariants) := by
  cases alt
  · obtain ⟨x,e,he⟩ := ordinary_orbit K n r
    obtain ⟨hk,hp⟩ := Pf.invariant_presentation K n r
    exact ⟨x,invariants_of_presentation e he _ hk hp⟩
  obtain ⟨x,e,he⟩ := alt_orbit K n r
  obtain ⟨_,_,hk,hp⟩ := Pf.alternating_presentation K n r
  exact ⟨x,invariants_of_presentation e he _ hk hp⟩

theorem pfaffian_singularities (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ)
    (alt : Bool) :
    IsIntegrallyClosed (Pf.RankRing K n r alt) ∧ Gorenstein (Pf.RankRing K n r alt) ∧
      StronglyFRegular (Pf.RankRing K n r alt) := by
  obtain ⟨x,⟨e⟩⟩ := invariant_model K n r alt
  let red := reductive K n
  obtain ⟨F⟩ := flag_existence K (group K n) red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨_,⟨_,_,h⟩,_⟩ := paired_face.{0} red d x
  let := h.ring.domain
  let := h.ring.normal
  let u := e.toRingEquiv
  have hs := (SplittingDomain.of_stronglyFRegular h.ring.strong).of_equiv u
  let := hs.domain
  let := h.ring.finite
  let := Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  exact ⟨IsIntegrallyClosed.of_equiv e.symm.toRingEquiv,gorenstein_equiv u h.ring.gorenstein,
    StronglyFRegular.of_affine K hs.strong⟩

end
end PhaseTwo.ManuscriptLate.Sp
