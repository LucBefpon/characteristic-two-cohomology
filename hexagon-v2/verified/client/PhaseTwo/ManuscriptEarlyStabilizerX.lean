import PhaseTwo.ManuscriptEarlyStabilizerCommute

/-! # The unreduced Borel stabilizer of the cascade tangent in Lemma 2.2 -/

namespace PhaseTwo.Manuscript.Stabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

variable [CharP K 2] [IsAlgClosed K] (r : d.CascadeParameters)

/-- The common kernel of the cascade characters on the torus. -/
def ann (d : F.Data) (R : Type) [CommRing R] [Algebra K R] :
    Subgroup ((Hull.scheme F.T.τ.range).Point R) where
  carrier := {t | annihilates d t}
  one_mem' i := (F.T.characterCoord_groupLike i.val).eval_one
  mul_mem' {s t} hs ht i := by
    rw [(F.T.characterCoord_groupLike i.val).eval_mul,hs i,ht i,one_mul]
  inv_mem' {t} ht i := by
    have h := (F.T.characterCoord_groupLike i.val).eval_mul t t⁻¹
    rw [mul_inv_cancel,(F.T.characterCoord_groupLike i.val).eval_one,ht i,one_mul] at h
    exact h.symm

/-- The additive kernel in α₂ to the power of the cascade cardinality. -/
def infinitesimal (R : Type) [CommRing R] [Algebra K R] :
    AddSubgroup (↥d.cascade → R) where
  carrier := {c | alphaKernel r c}
  zero_mem' := ⟨fun _ => by simp,by simp⟩
  add_mem' {c b} hc hb := by
    refine ⟨fun i => ?_,?_⟩
    · rw [Pi.add_apply,AffineGroup.add_sq K,hc.1,hb.1,zero_add]
    · simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,hc.2,hb.2,zero_add]
  neg_mem' {c} hc := by
    have he : -c = c := neg_eq_of_add_eq_zero_right (CharTwo.twice K c)
    rw [he]
    exact hc

variable [Algebra.FiniteType K A] (red : G.Reductive)

def parameters (red : G.Reductive) (r : d.CascadeParameters)
    (R : Type) [CommRing R] [Algebra K R] :
    ann d R × Multiplicative (infinitesimal r R) →* G.Point R where
  toFun p := upper r p.2.toAdd.val * (Hull.incl _).point p.1.val
  map_one' := by
    change upper r (0 : ↥d.cascade → R) * (Hull.incl _).point 1 = _
    rw [upper_zero,map_one,mul_one]
  map_mul' p q := by
    have h := commute r q.2.toAdd.property p.1.property
    change upper r (p.2.toAdd.val + q.2.toAdd.val) * (Hull.incl _).point (p.1.val * q.1.val) = _
    rw [upper_add r red,map_mul,mul_assoc,mul_assoc,h.left_comm]

theorem parameters_injective : Function.Injective (parameters red r R) := by
  intro p q h
  obtain ⟨hc,ht⟩ := unique red r (c := p.2.toAdd.val) (b := q.2.toAdd.val)
    (s := p.1.val) (t := q.1.val) h
  exact Prod.ext (Subtype.ext ht) (Multiplicative.toAdd.injective (Subtype.ext hc))

/-- The second equality of Lemma 2.2 on arbitrary commutative test algebras.
The right side is an injective group homomorphism from the printed direct
product. Its formula is the ordered product of the positive parameters
followed by the torus inclusion. -/
theorem lemma2_2_X :
    points F.plus R ⊓ (G.adjoint.schemeStabilizer (G.model.atVector (∑ i, r.E i))).points R =
      (parameters red r R).range := by
  apply Subgroup.ext
  intro x
  rw [Subgroup.mem_inf,scheme_test]
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨u,t,hu,rfl⟩ := factor red F d x hx
    obtain ⟨c,rfl⟩ := lift_parameters red r t hu he
    obtain ⟨ht,hc⟩ := (criterion red r c t).mp he
    exact ⟨(⟨t,ht⟩,Multiplicative.ofAdd ⟨c,hc⟩),rfl⟩
  rintro ⟨p,rfl⟩
  refine ⟨Subgroup.mul_mem _ (hull_mono (rising_plus red F d)
    (upper_rising r red p.2.toAdd.val)) (torus_plus F ⟨p.1.val,rfl⟩),?_⟩
  exact (criterion red r p.2.toAdd.val p.1.val).mpr ⟨p.1.property,p.2.toAdd.property⟩

theorem parameters_extend {S : Type} [CommRing S] [Algebra K S]
    (φ : R →ₐ[K] S) (p : ann d R × Multiplicative (infinitesimal r R)) :
    Point.extend φ (parameters red r R p) =
      upper r (fun i => φ (p.2.toAdd.val i)) * (Hull.incl _).point (Point.extend φ p.1.val) := by
  change Point.extend φ (upper r _ * (Hull.incl _).point p.1.val) = _
  rw [map_mul,upper_map]
  rfl

end
end PhaseTwo.Manuscript.Stabilizer
