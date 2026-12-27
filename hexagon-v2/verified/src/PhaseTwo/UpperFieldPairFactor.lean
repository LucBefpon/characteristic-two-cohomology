import PhaseTwo.UpperFieldPairScalar

/-! # Factorization over all algebras of the ground field -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
open Algebra.TensorProduct
variable {S : Type} [CommRing S] [Algebra K S]
    {L : Type} [Field L] [Algebra K L]
    {E : Subgroup ((G.extendField L).Point L)}
    (p : Decomposes (f.scalarExtension L) (v.scalarExtension L) E)

include p

theorem Decomposes.ground_unique (x y : D.Point S) (u w : H.Point S)
    (e : f.point x * v.point u = f.point y * v.point w) : x = y ∧ u = w := by
  have h (t : C ⊗[K] B) : productMap x.eval u.eval t = productMap y.eval w.eval t := by
    obtain ⟨a,rfl⟩ := p.ground_surjective t
    rw [pair_eval,pair_eval,e]
  constructor
  · refine Point.ext (AlgHom.ext fun a => ?_)
    simpa only [productMap_apply_tmul,map_one,mul_one] using h (a ⊗ₜ[K] (1:B))
  refine Point.ext (AlgHom.ext fun b => ?_)
  simpa only [productMap_apply_tmul,map_one,one_mul] using h ((1:C) ⊗ₜ[K] b)

theorem Decomposes.ground_image (g : G.Point S) :
    g ∈ (p.subgroup.incl.point (R := S)).range ↔
      ∃ (x : D.Point S) (u : H.Point S), f.point x * v.point u = g := by
  rw [p.subgroup.immersion.points,p.subgroup.kernel]
  change RingHom.ker (pairPull f v).toRingHom ≤ RingHom.ker g.eval.toRingHom ↔ _
  constructor
  · intro h
    let q := (pairPull f v).liftOfSurjective p.ground_surjective g.eval h
    refine ⟨pairFirst q,pairSecond q,?_⟩
    rw [pair_point]
    exact Point.ext (AlgHom.ext (AlgHom.liftOfSurjective_apply _ p.ground_surjective _ h))
  rintro ⟨x,u,rfl⟩ a ha
  change (f.point x * v.point u).eval a = 0
  rw [← pair_eval,show pairPull f v a = 0 from ha,map_zero]

theorem Decomposes.left : Inside f p.subgroup.incl := by
  intro S _ _ g
  rintro ⟨x,rfl⟩
  exact (p.ground_image _).mpr ⟨x,1,by rw [map_one,mul_one]⟩

theorem Decomposes.right : Inside v p.subgroup.incl := by
  intro S _ _ g
  rintro ⟨x,rfl⟩
  exact (p.ground_image _).mpr ⟨1,x,by rw [map_one,one_mul]⟩

theorem Decomposes.factors (x : p.subgroup.scheme.Point S) :
    ∃ (t : D.Point S) (u : H.Point S), f.point t * v.point u = p.subgroup.incl.point x :=
  (p.ground_image _).mp ⟨x,rfl⟩

def Decomposes.torus (x : p.subgroup.scheme.Point S) : D.Point S := (p.factors x).choose

def Decomposes.radical (x : p.subgroup.scheme.Point S) : H.Point S :=
  (p.factors x).choose_spec.choose

theorem Decomposes.formula (x : p.subgroup.scheme.Point S) :
    f.point (p.torus x) * v.point (p.radical x) = p.subgroup.incl.point x :=
  (p.factors x).choose_spec.choose_spec

theorem Decomposes.torus_eq (x : p.subgroup.scheme.Point S) {t : D.Point S} {u : H.Point S}
    (e : f.point t * v.point u = p.subgroup.incl.point x) : p.torus x = t :=
  (p.ground_unique _ _ _ _ ((p.formula x).trans e.symm)).1

end PhaseTwo.UpperField
