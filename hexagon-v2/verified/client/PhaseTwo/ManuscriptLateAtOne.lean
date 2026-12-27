import PhaseTwo.ManuscriptLateCentral
import PhaseTwo.SpanGroupImage
import CharTwo.Intersection

/-! # Theorem 12.6, detecting nonreducedness at the identity

The annihilator of the nilradical is conjugation-stable. If every
jet at the identity factors through the reduced locus, the Krull
intersection lemma supplies an element of this annihilator nonzero
at the identity. Every involution orbit closure contains the identity,
so the annihilator is the whole coordinate ring.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.Extension.Integration CharTwo.AstraSprint.Orbit
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 840000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

def NilAnnihilator (G : AffineGroup K A) : Ideal A where
  carrier := {f | ∀ a, Inversion.restrict G.σ a = 0 → f*a ∈ Inversion.equations G.σ}
  zero_mem' _ _ := by rw [zero_mul]; exact Ideal.zero_mem _
  add_mem' := by
    intro f g hf hg a ha
    rw [add_mul]
    exact Ideal.add_mem _ (hf a ha) (hg a ha)
  smul_mem' := by
    intro f g hg a ha
    rw [smul_eq_mul,mul_assoc]
    exact Ideal.mul_mem_left _ _ (hg a ha)

theorem raw_le_annihilator (G : AffineGroup K A) :
    Inversion.equations G.σ ≤ NilAnnihilator G :=
  fun _ hf _ _ => Ideal.mul_mem_right _ _ hf

theorem raw_pull (e : G.Hom G) {a : A} (ha : a ∈ Inversion.equations G.σ) :
    e.pull a ∈ Inversion.equations G.σ := by
  let x : G.Point (A ⧸ Inversion.equations G.σ) := ⟨Ideal.Quotient.mkₐ K _⟩
  have hx : x^2 = 1 := (raw_group_test x).mp fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (raw_group_test (e.point x)).mpr (by rw [← map_pow,hx,map_one]) ha

theorem stable_annihilator {f : A} (h : f ∈ NilAnnihilator G) (g : G.Point K) :
    (conjugate g).pull f ∈ NilAnnihilator G := by
  intro a ha
  have ht : Inversion.restrict G.σ ((conjugate g⁻¹).pull a) = 0 := by
    rw [← Hom.pullI_restrict,ha,map_zero]
  have hv := raw_pull (conjugate g) (h _ ht)
  rwa [map_mul,← AlgHom.comp_apply,← conjugate_mul,mul_inv_cancel,conjugate_one,
    AlgHom.id_apply] at hv

def ReducedJets (G : AffineGroup K A) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (z : R →ₐ[K] K), IsNilpotent (RingHom.ker z) →
    ∀ x : G.Point R, x^2 = 1 → Point.extend z x = 1 → OnLocus x

variable [Algebra.FiniteType K A]

theorem annihilator_jet (hj : ReducedJets G) :
    ∃ f ∈ NilAnnihilator G, G.ε f = 1 := by
  let J := Inversion.equations G.σ
  let p := Ideal.Quotient.mkₐ K J
  let v : (A ⧸ J) →ₐ[K] K := Ideal.Quotient.liftₐ J G.ε
    (fun _ h => (raw_group_test (1 : G.Point K)).mpr (one_pow _) h)
  let := Algebra.FiniteType.isNoetherianRing K (A ⧸ J)
  obtain ⟨e,he,hfix⟩ := krull_intersection_factor (RingHom.ker v)
  obtain ⟨f,hf⟩ := Ideal.Quotient.mkₐ_surjective K J (1-e)
  change p f = 1-e at hf
  refine ⟨f,?_,?_⟩
  · intro a ha
    have hh : e * p a = p a := by
      apply hfix
      intro n
      apply Ideal.pow_le_pow_right (show n ≤ n+1 by omega)
      apply (jet_eq_zero v n _).mp
      let x : G.Point (Jets v n) := ⟨(jet v n).comp p⟩
      have hx : x^2 = 1 := by
        apply (raw_group_test x).mp
        intro b hb
        change jet v n (p b) = 0
        rw [show p b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]
      exact OnLocus.iff.mp (hj _ (residue_nil v n) x hx rfl) a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p (f*a) = 0
    rw [map_mul,hf,sub_mul,one_mul,hh,sub_self]
  change v (p f) = 1
  rw [hf,map_sub,map_one,RingHom.mem_ker.mp he,sub_zero]

variable [CharP K 2] [IsAlgClosed K]

theorem reduced_of_jets (red : G.Reductive) (hj : ReducedJets G) :
    IsReduced (A ⧸ Inversion.equations G.σ) := by
  obtain ⟨f,hf,he⟩ := annihilator_jet hj
  have ht : NilAnnihilator G = ⊤ := by
    by_contra h
    obtain ⟨I,hI,hsub⟩ := Ideal.exists_le_maximal (NilAnnihilator G) h
    obtain ⟨v,hv⟩ := Vertex.maximal_character K I
    let y : G.Point K := ⟨v⟩
    have hy : y^2 = 1 := (raw_group_test y).mp fun _ ha =>
      show _ ∈ RingHom.ker v from hv.symm ▸ hsub (raw_le_annihilator G ha)
    obtain ⟨x,hx⟩ := (expEquiv red).surjective ⟨y,hy⟩
    have hy' : (expPoint red x).val = y := congrArg Subtype.val hx
    have hh : groupRestrict red x f = 0 := by
      apply (group_zero red x f).mpr
      intro g
      have hp : (conjugate g⁻¹).pull f ∈ RingHom.ker v :=
        hv.symm ▸ hsub (stable_annihilator hf g⁻¹)
      change ((conjugate g⁻¹).point y).eval f = 0 at hp
      rwa [conjugate_point,show base K g⁻¹ = g⁻¹ from rfl,inv_inv,← hy'] at hp
    have hn := congrArg (groupOne red x) hh
    rw [groupOne_apply,he,map_zero] at hn
    exact one_ne_zero hn
  constructor
  intro y hy
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Inversion.equations G.σ) y
  obtain ⟨n,hn⟩ := hy
  rw [← map_pow] at hn
  have ha := (Inversion.restrict_eq_zero G.σ).mpr
    ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp hn⟩
  have hm : (1 : A) ∈ NilAnnihilator G := by rw [ht]; exact Submodule.mem_top
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [one_mul] using hm _ ha)

end
end PhaseTwo.ManuscriptLate
