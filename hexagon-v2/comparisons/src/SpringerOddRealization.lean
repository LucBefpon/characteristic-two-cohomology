import SpringerOddPacket
import SpringerSmoothMaps
import PhaseTwo.DerivedCoverModel
import PhaseTwo.DerivedCoverCentral

/-!
# The odd-characteristic central isogeny with visible coroot coordinates

We realize the normal closure of the lifted torus over the perfect group
itself. The coordinate functions are retained for testing a categorical
cover and for lifting the split torus on all test rings.
-/
noncomputable section
namespace SpringerOddRealization
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open SpringerDerivedTorus
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def coord (i : Node d) : (Node d → Kˣ) →* Kˣ where
  toFun z := z i
  map_one' := rfl
  map_mul' _ _ := rfl

variable [IsAlgClosed K] [Algebra.FiniteType K A]

section Normal
variable [IsDomain A]

theorem normal_span (g : Geometry d) (hp : _root_.commutator (G.Point K) = ⊤) :
    Subgroup.normalClosure (Set.range (scTorusMap d K)) = ⊤ := by
  let H := Subgroup.normalClosure (Set.range (scTorusMap d K))
  have ht : F.T.τ.range ≤ H := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨z,rfl⟩ := coroot_points g hp t
    exact Subgroup.subset_normalClosure ⟨z,by
      rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground]⟩
  refine top_unique fun x _ => Bruhat.generate g H ht ?_ x
  intro a ha q t
  rcases (d.mem_signedRoots _).mp ha with h|h
  · exact root_in_normal q (d.coroot a) (by rw [(d.reflection _ h).1]; decide)
      (fun z => ht ⟨_,rfl⟩) t
  have hn : Lattice.pair a (d.coroot (-a)) ≠ 0 := by
    have e := (d.reflection _ h).1
    rw [neg_pair] at e
    omega
  exact root_in_normal q _ hn (fun z => ht ⟨_,rfl⟩) t

variable [IsIntegrallyClosed A]

theorem realization [NeZero (2 : K)] (g : Geometry d) (hp : _root_.commutator (G.Point K) = ⊤) :
    ∃ (X : Type) (_ : Group X) (D : Realization G (Node d) X),
      NoFiniteImage X ∧ Function.Surjective D.π ∧
      ∃ v : (Node d → Kˣ) →* X, (∀ z, D.π (v z) = scTorusMap d K z) ∧
        ∀ i z, D.c i (v z) = (z i : K) := by
  obtain ⟨P,hP⟩ := SpringerOddPacket.packet g hp
  let t := Lift.scalarMap (P := P) (scTorusMap d K) coord hP
  let X := Subgroup.normalClosure (Set.range t)
  let v : (Node d → Kˣ) →* X := t.codRestrict X (fun z => Subgroup.subset_normalClosure ⟨z,rfl⟩)
  let π := (Lift.proj P).comp X.subtype
  have onto : Function.Surjective π := by
    rw [←MonoidHom.range_eq_top,show π = _ from rfl,MonoidHom.range_comp,Subgroup.range_subtype,
      show X = _ from rfl,Subgroup.map_normalClosure _ _ (Lift.proj_surj P),←Set.range_comp]
    exact normal_span g hp
  have ev (x : G.Point K) (a : A) : G.ε (G.rightPull x a) = x.eval a := by
    change G.regular (G.regularR x a) 1 = _
    rw [G.regular_right,one_mul]
    rfl
  have factor (i : Node d) (y : X) :
      ∃ b, G.ε b = Lift.coeff i y.val ∧ ∀ x : X,
        Lift.coeff i (x*y).val * (π x).eval (P.f i) = Lift.coeff i x.val * (π x).eval b := by
    refine ⟨y.val.u i,rfl,fun x => ?_⟩
    have h := congrArg G.ε (Lift.mul_u x.val y.val i)
    rw [map_mul,map_mul,ev,ev,mul_comm] at h
    exact h
  let D : Realization G (Node d) X :=
    { n := P.n
      pos := P.pos
      π := π
      f := P.f
      norm := P.norm
      c := fun i x => Lift.coeff i x.val
      one := P.norm
      power := fun i x => Lift.coeff_power i x.val
      factor := factor
      frame := fun i => (Lift.frame i X.subtype).some }
  refine ⟨X,inferInstance,D,normal_torus_no_finite t,onto,v,fun _ => rfl,fun i z => ?_⟩
  change G.ε ((z i : K) • P.f i) = _
  rw [map_smul,P.norm,smul_eq_mul,mul_one]

end Normal

/-- A central isogeny over the perfect group, carrying the lifted
geometric coroot torus and regular functions reading all its coordinates. -/
theorem isogeny (p : ℕ) [Fact p.Prime] [CharP K p] [NeZero (2 : K)]
    (hs : SmoothConnected G) (g : Geometry d) (hp : _root_.commutator (G.Point K) = ⊤) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (Y : AffineGroup K B) (π : Y.Hom G), SmoothConnected Y ∧ CentralIsogeny π ∧
      ∃ (v : (Node d → Kˣ) →* Y.Point K) (u : Node d → B),
        (∀ z, π.point (v z) = scTorusMap d K z) ∧ ∀ i z, (v z).eval (u i) = (z i : K) := by
  let := hs.domain p
  let := hs.normal p
  obtain ⟨X,_,D,hn,ho,v,hv,hu⟩ := realization g hp
  let := D.finiteType
  let := D.domain hn
  have hπ : CentralIsogeny D.morph :=
    ⟨D.finite,SpringerSmoothMaps.faithful g.separating (D.point_surjective ho),
      fun _ _ _ _ h => D.central hn h⟩
  refine ⟨D.ring,inferInstance,inferInstance,inferInstance,D.group,D.morph,
    SpringerSmoothMaps.smooth_connected p D.group,hπ,D.point.comp v,D.minor,?_,?_⟩
  · exact fun z => (D.point_morph _).trans (hv z)
  · exact fun i z => (D.point_minor _ _).trans (hu i z)

#print axioms normal_span
#print axioms realization
#print axioms isogeny

end SpringerOddRealization
