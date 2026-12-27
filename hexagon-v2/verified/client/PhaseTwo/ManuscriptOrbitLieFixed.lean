import PhaseTwo.ManuscriptOrbitLieNormal

/-!
# The normalized lower ring as invariants under the preimage

The inclusion of the normalized Lie orbit rings is induced by π* on
regular functions of the ambient groups. Descent of the entire scheme
stabilizer uses the fppf lifting property of the isogeny.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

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


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

open CharTwo.AstraSprint.TheoremD _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen

variable (red : G.Reductive) (redY : Y.Reductive) (he : lieImage π y = x)

theorem fixed_iff (hπ : CentralIsogeny π) (x : Null G) (a : A) :
    Translation.Fixed (fiber red π x).incl a ↔ ∃ c : normal red x, π.pull c.val = a := by
  constructor
  · intro h
    have hr : a ∈ π.pull.range := by
      apply (hπ.rightInvariants_eq _).mpr
      intro R _ _ g z hz
      have hm : z ∈ ((fiber red π x).incl.point (R := R)).range := by
        rw [SubgroupEquations.range]
        change π.point z ∈ (stab red x).points R
        rw [hz]
        exact Subgroup.one_mem _
      obtain ⟨u,rfl⟩ := hm
      exact h R g u
    obtain ⟨b,rfl⟩ := hr
    refine ⟨⟨b,(invariant_lie red x b).mpr ?_⟩,rfl⟩
    intro R _ _ z hz g
    obtain ⟨S,_,_,f,u,hf,hu⟩ := Translation.lift_test hπ z
    obtain ⟨T,_,_,e,v,he,hv⟩ := Translation.lift_test hπ (Point.extend f g)
    let u' := Point.extend e u
    have hu' : π.point u' = Point.extend e (Point.extend f z) :=
      congrArg (Point.extend e) hu
    have hm : u' ∈ ((fiber red π x).incl.point (R := T)).range := by
      rw [SubgroupEquations.range]
      change π.point u' ∈ (stab red x).points T
      rw [hu']
      exact (stab red x).extend e _ ((stab red x).extend f z hz)
    obtain ⟨d,hd⟩ := hm
    have hh := h T v d
    rw [hd] at hh
    change (π.point (v * u')).eval b = (π.point v).eval b at hh
    rw [map_mul,hu',hv,← map_mul,← map_mul] at hh
    exact hf (he hh)
  rintro ⟨c,rfl⟩ R _ _ g d
  have hu : (fiber red π x).incl.point d ∈ (fiber red π x).points R :=
    by rw [← SubgroupEquations.range]; exact ⟨d,rfl⟩
  change (π.point (g * (fiber red π x).incl.point d)).eval c.val = (π.point g).eval c.val
  rw [map_mul]
  exact (invariant_lie red x _).mp c.property R _ hu _

include he

theorem stab_map {g : Y.Point R} (hg : g ∈ (stab redY y).points R) :
    π.point g ∈ (stab red x).points R := by
  apply (fiber_iff red redY he g).mpr
  rw [(pos_eq redY y g).mp hg]

def inclusion (he : lieImage π y = x) : normal red x →ₐ[K] normal redY y :=
  (π.pull.comp (normal red x).val).codRestrict _ fun a => by
    refine (invariant_lie redY y _).mpr ?_
    intro R _ _ z hz g
    change (π.point (g*z)).eval a.val = (π.point g).eval a.val
    rw [map_mul]
    exact (invariant_lie red x _).mp a.property R _ (stab_map red redY he hz) _

theorem inclusion_injective (hπ : CentralIsogeny π) :
    Function.Injective (inclusion red redY he) :=
  fun _ _ eq => Subtype.ext (hπ.pull_injective (congrArg Subtype.val eq))

theorem ordinary_map (a : ordinary red x) : π.pull a.val ∈ ordinary redY y := by
  obtain ⟨b,hb⟩ := a.property
  exact ⟨π.pullN b,(pull_map red redY he b).trans (congrArg π.pull hb)⟩

def projection (he : lieImage π y = x) : ordinary red x →ₐ[K] ordinary redY y :=
  (π.pull.comp (ordinary red x).val).codRestrict _ (ordinary_map red redY he)

theorem projection_injective (hπ : CentralIsogeny π) :
    Function.Injective (projection red redY he) :=
  fun _ _ eq => Subtype.ext (hπ.pull_injective (congrArg Subtype.val eq))

end PhaseTwo.ManuscriptOrbit.LieTranslation
