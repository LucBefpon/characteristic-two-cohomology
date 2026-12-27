import PhaseTwo.ManuscriptDegreesOdd
import CharTwo.VertexDualityInput

/-! # Opposition sums and descent through the central torus -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.DegreeTable
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : ℕ} {R : CartanSystem n} {ht : HasType d R}
    (red : G.Reductive) (sc : SimplyConnected ht)

/-- Vanishing on every one-parameter subgroup of the central torus. Membership in this
subgroup is tested by commutation of its actual points with all geometric group points. -/
def TrivialCentral (F : G.Flag) (a : F.P) : Prop :=
  ∀ v : F.Y, (∀ (g : G.Point K) (z : Kˣ),
    F.T.τ (cocharacter v z) * g = g * F.T.τ (cocharacter v z)) → pair a v = 0

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem pairing_central (d : F.Data) (a : F.P) (v : F.Y)
    (hv : ∀ (g : G.Point K) (z : Kˣ), F.T.τ (cocharacter v z) * g = g * F.T.τ (cocharacter v z)) :
    pair (d.w₀ a) v = pair a v := by
  obtain ⟨n,_,hn⟩ := d.longest
  apply sub_eq_zero.mp
  apply powers_separate (K := K)
  intro z
  rw [zpow_sub,←character_pair,←character_pair]
  obtain ⟨t,ht,hw⟩ := hn (cocharacter v z)
  rw [mul_assoc,hv n z,inv_mul_cancel_left] at ht
  have hh : character (d.w₀ a) (cocharacter v z) = character a t := hw a
  rw [hh,F.T.injective ht,mul_inv_cancel]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem trivial_central {a : F.P} (h : a ∈ d.Γ) : TrivialCentral F a := by
  intro v hv
  have he := pairing_central d a v hv
  have ht : d.w₀ a = -a := (neg_neg _).symm.trans (congrArg Neg.neg ((d.mem_Γ a).mp h).symm)
  rw [ht,neg_pair] at he
  omega

include red in
theorem coordinate_ext (t : HasType d R) {a b : F.P} (ha : TrivialCentral F a)
    (hb : TrivialCentral F b) (hc : ∀ i, pair a (t.simpleCoroot i) = pair b (t.simpleCoroot i)) :
    a = b := by
  apply d.coroots_central_ext
  · intro x hx
    rw [t.roots_eq red] at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [t.coroot_eq red hy,t.pair_any_corootMap,t.pair_any_corootMap]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]
  intro k
  obtain ⟨r,hr⟩ := root_structure K G red F d
  let q := r.ordinary red hr
  let B := q.representative.bigCell (q.parameters.contracts q.positive) q.dense
  have h (g : G.Point K) := q.parameters.central B g k
  exact (ha (d.central k) h).trans (hb (d.central k) h).symm

include red in
theorem criterion (t : HasType d R) (a : F.P) :
    a ∈ d.Λ ↔ TrivialCentral F a ∧ R.SelfDual (fun i => pair a (t.simpleCoroot i)) ∧
      ∀ i, 0 ≤ pair a (t.simpleCoroot i) := by
  change (a ∈ d.Γ ∧ d.Dominant a) ↔ _
  rw [d.dominant_iff_simple red]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨trivial_central ha,fun i => ?_,fun i => hb _ (t.simple_mem_simpleRoots i)⟩
    dsimp only
    rw [←t.pair_neg_w₀_simpleCoroot red,←(d.mem_Γ _).mp ha]
  rintro ⟨ha,hb,hc⟩
  refine ⟨(d.mem_Γ a).mpr ?_,?_⟩
  · apply coordinate_ext red t ha
    · intro v hv
      rw [neg_pair]
      rw [pairing_central d a v hv,ha v hv,neg_zero]
    intro i
    rw [t.pair_neg_w₀_simpleCoroot red]
    exact (hb i).symm
  intro b h
  let i := t.simpleEquiv.symm ⟨b,h⟩
  have he : t.simple i = b := congrArg Subtype.val (t.simpleEquiv.apply_symm_apply ⟨b,h⟩)
  rw [←he]
  exact hc i

/-- The tuple in fundamental coordinates represents an actual character trivial on the
central torus if and only if the following integral lifting predicate holds. -/
def Descends (t : HasType d R) (c : Fin n → ℕ) : Prop :=
  ∃ a : F.P, TrivialCentral F a ∧ ∀ i, pair a (t.simpleCoroot i) = c i

include red in
theorem descent (t : HasType d R) (q : ℕ) :
    (G.FirstExtq q ≠ ⊥ ↔ ∃ c, R.DomSelfDual c ∧ Descends t c ∧
      (∑ i ∈ R.repSet, (c i : ℤ) * orbitDegree R i) = q) ∧
    (G.Hq q ≠ ⊥ ↔ ∃ c, R.DomSelfDual c ∧ Descends t c ∧
      (∑ i ∈ R.repSet, (c i : ℤ) * orbitDegree R i) = q) := by
  rw [show (G.Hq q ≠ ⊥) ↔ G.FirstExtq q ≠ ⊥ from not_congr (Data.parity_zero_iff G q).symm,
    and_self,d.ext_degree_support red q]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨h₁,h₂,h₃⟩ := (criterion red t _).mp a.property
    let c (i : Fin n) := (pair a.val (t.simpleCoroot i)).toNat
    have hc : R.DomSelfDual c := fun i => congrArg Int.toNat (h₂ i)
    have he (i) : pair a.val (t.simpleCoroot i) = c i := (Int.toNat_of_nonneg (h₃ i)).symm
    refine ⟨c,hc,⟨a,h₁,he⟩,?_⟩
    rw [←orbit_sum hc,←ha,t.degree_eq red]
    exact Finset.sum_congr rfl fun i _ => by rw [he]
  rintro ⟨c,hc,⟨a,ha,he⟩,hq⟩
  have hl : a ∈ d.Λ := by
    apply (criterion red t a).mpr
    refine ⟨ha,fun i => ?_,fun i => ?_⟩
    · dsimp only
      rw [he,he,hc i]
    rw [he]
    exact Int.natCast_nonneg _
  refine ⟨⟨a,hl⟩,?_⟩
  change d.degree a = _
  rw [t.degree_eq red,←hq,←orbit_sum hc]
  exact Finset.sum_congr rfl fun i _ => by rw [he]

end
end PhaseTwo.ManuscriptDegrees
