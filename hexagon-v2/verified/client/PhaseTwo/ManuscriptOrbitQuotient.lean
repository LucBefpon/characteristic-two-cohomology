import PhaseTwo.ManuscriptOrbitCascadeCover
import PhaseTwo.ManuscriptOrbitRetraction
import PhaseTwo.ManuscriptOrbitTrivial

/-!
# The moving Borel presents the same quotient as the full stabilizer

Restrict the actual map from C_y to the pointed orbit fiber. The proven
product decomposition gives fppf local lifts in B_y^L. The retraction
onto T_J makes this map a split torsor, so it satisfies the full
homogeneous quotient predicate of the orbit construction.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.OrbitOpen _root_.PhaseTwo.Rep

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {n : G.Point K} {D P V : G.SubgroupEquations}
    {H U : Subgroup (G.Point K)} {Q : Target K} {m : Morphism (groupFunctor D.scheme) Q}

def inclMap (h : D.ideal ≤ P.ideal) : P.scheme.Hom D.scheme where
  pull := Ideal.Quotient.factorₐ K h
  product := by
    intro R _ _ x y
    apply D.immersion.injective
    rw [map_mul]
    exact map_mul P.incl.point x y

theorem inclMap_point (h : D.ideal ≤ P.ideal) (x : P.scheme.Point R) :
    D.incl.point ((inclMap h).point x) = P.incl.point x := rfl

theorem incl_mem (x : P.scheme.Point R) : P.incl.point x ∈ P.points R := by
  rw [← P.range]
  exact ⟨x,rfl⟩

def restrictMap (m : Morphism (groupFunctor D.scheme) Q) (h : D.ideal ≤ P.ideal) :
    Morphism (groupFunctor P.scheme) Q where
  app b := m.app ((inclMap h).point b)
  nat u _ := m.nat u _

theorem restrict_fibers (hp : D.ideal ≤ P.ideal)
    (hm : Homogeneous (inside D V) m)
    (hv : V.ideal = (closed H).ideal)
    {T : Subgroup (G.Point K)} (ht : (inter P (closed H)).ideal = (closed T).ideal)
    (x y : P.scheme.Point R) :
    (restrictMap m hp).app x = (restrictMap m hp).app y ↔
      P.incl.point (x⁻¹*y) ∈ (closed T).points R := by
  change m.app ((inclMap hp).point x) = m.app ((inclMap hp).point y) ↔ _
  rw [hm.fibers,← map_inv,← map_mul,← points_iff ht]
  change D.incl.point ((inclMap hp).point (x⁻¹*y)) ∈ V.points R ↔
    P.incl.point (x⁻¹*y) ∈ P.points R ∧ P.incl.point (x⁻¹*y) ∈ (closed H).points R
  rw [inclMap_point,points_iff hv,and_iff_right (incl_mem _)]

def toHull {B : Subgroup (G.Point K)} (h : (closed B).ideal ≤ P.ideal) :
    P.scheme.Hom (Hull.scheme B) where
  pull := Ideal.Quotient.factorₐ K (show Hull.ideal B ≤ P.ideal from h)
  product := by
    intro R _ _ x y
    apply Hull.point_inj B
    rw [map_mul]
    exact map_mul P.incl.point x y

def ofHull {T : Subgroup (G.Point K)} (h : P.ideal ≤ (closed T).ideal) :
    (Hull.scheme T).Hom P.scheme where
  pull := Ideal.Quotient.factorₐ K (show P.ideal ≤ Hull.ideal T from h)
  product := by
    intro R _ _ x y
    apply P.immersion.injective
    rw [map_mul]
    exact map_mul (Hull.incl T).point x y

theorem section_of_retract {B T : Subgroup (G.Point K)}
    (hb : (closed B).ideal ≤ P.ideal) (ht : P.ideal ≤ (closed T).ideal)
    (hr : Retracts B T) : ∃ r, Section (ofHull ht) r := by
  obtain ⟨hle,p,hp⟩ := hr
  let q := toHull hb
  refine ⟨p.comp q,?_⟩
  intro R _ _ t
  have he : q.point ((ofHull ht).point t) = (Hull.along hle).point t := by
    apply Hull.point_inj B
    rfl
  change p.point (q.point ((ofHull ht).point t)) = t
  rw [he,hp]

theorem restrict_quotient [Algebra.FiniteType K A] (hm : Homogeneous (inside D V) m)
    (hv : V.ideal = (closed H).ideal)
    (hf : BorelFactor F n D H U) (hr : Retracts F.plus (fixed_torus F n)) :
    Homogeneous (inside (movingStab F n D) (closed (fixed_torus F n)))
      (restrictMap m moving_le) := by
  let P := movingStab F n D
  let T := fixed_torus F n
  have hp : D.ideal ≤ P.ideal := moving_le
  have hb : (closed F.plus).ideal ≤ P.ideal := le_sup_of_le_left le_sup_right
  have ht : P.ideal ≤ (closed T).ideal := le_trans
    (show P.ideal ≤ (inter P (closed H)).ideal from le_sup_left) hf.overlap.le
  let i := ofHull ht
  let f := restrictMap m hp
  have hcos : Cosets f i := by
    intro R _ _ x y
    rw [show f = _ from rfl,restrict_fibers hp hm hv hf.overlap]
    constructor
    · rintro ⟨t,he⟩
      exact ⟨t,P.immersion.injective he⟩
    exact fun ⟨t,he⟩ => ⟨t,congrArg P.incl.point he⟩
  obtain ⟨r,hr'⟩ := section_of_retract hb ht hr
  refine ⟨covered_coset hcos hr' ?_,fun x y => restrict_fibers hp hm hv hf.overlap x y⟩
  intro R _ _ q
  obtain ⟨S,_,_,u,z,hu,hz,_⟩ := hm.cover q
  obtain ⟨b,hb',j,hj,he⟩ := hf.full _ (incl_mem z)
  rw [← P.range] at hb'
  obtain ⟨y,rfl⟩ := hb'
  apply descend_coset hcos hr' hu (x := y)
  rw [hz,eq_comm]
  change m.app ((inclMap hp).point y) = _
  rw [hm.fibers]
  change D.incl.point (((inclMap hp).point y)⁻¹ * z) ∈ V.points S
  rw [map_mul,map_inv,inclMap_point,← he,inv_mul_cancel_left,points_iff hv]
  exact hj

end PhaseTwo.ManuscriptOrbit
