import PhaseTwo.ManuscriptOrbitLiePositions

/-!
# The ordinary and normalized Lie orbit rings inside K[Y]

We identify the normalization from the chain theorem with the functions
fixed by the full stabilizer on every test algebra.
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

abbrev ordinary (redY : Y.Reductive) (y : Null Y) := (pull redY y).range

abbrev normal (redY : Y.Reductive) (y : Null Y) :=
  DefectGood.model (closureAction redY.smooth y.property) (atRep y.property)

abbrev normalMap (redY : Y.Reductive) (y : Null Y) :=
  DefectGood.inclusion (closureAction redY.smooth y.property) (atRep y.property) redY.smooth

theorem normalizes (redY : Y.Reductive) (y : Null Y) :
    Normalizes (closureAction redY.smooth y.property)
      (modelAction (closureAction redY.smooth y.property) (atRep y.property) redY.smooth)
      (normalMap redY y) := by
  let : Algebra.FiniteType K Y.Cone :=
    Algebra.FiniteType.of_surjective _ Y.polyD.restrict_surjective
  exact chain_normalizes redY (restriction_and_images redY y).2.2.1

theorem pulled_lie (redY : Y.Reductive) (y : Null Y) (b : Y.Cone) :
    (normalMap redY y (quotient y.property b)).val = pull redY y b :=
  compare_pull (Y.separating_of_smooth redY.smooth) (cone_model redY.smooth y.property).equiv
    (cone_model redY.smooth y.property).base b

theorem ordinary_le (redY : Y.Reductive) (y : Null Y) : ordinary redY y ≤ normal redY y := by
  rintro _ ⟨b,rfl⟩
  exact pulled_lie redY y b ▸ (normalMap redY y (quotient y.property b)).property

theorem ordinary_iff (redY : Y.Reductive) (y : Null Y) (a : A) :
    a ∈ ordinary redY y ↔ ∃ b : Coord y.property, (normalMap redY y b).val = a := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,pulled_lie redY y b⟩
  rintro ⟨b,rfl⟩
  obtain ⟨c,rfl⟩ := quotient_surjective y.property b
  exact ⟨c,(pulled_lie redY y c).symm⟩

theorem fractions_lie (redY : Y.Reductive) (y : Null Y) (a : A) :
    a ∈ normal redY y ↔ ∃ b c : Y.Cone, pull redY y c ≠ 0 ∧
      a * pull redY y c = pull redY y b := by
  let := redY.domain
  constructor
  · intro ha
    obtain ⟨b,c,hc,h⟩ := (normalizes redY y).birational ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := quotient_surjective y.property b
    obtain ⟨c,rfl⟩ := quotient_surjective y.property c
    refine ⟨b,c,mt ((cone_model redY.smooth y.property).ker
      (Y.separating_of_smooth redY.smooth) c).mpr hc,?_⟩
    rw [← pulled_lie,← pulled_lie]
    exact congrArg Subtype.val h
  rintro ⟨b,c,hc,h⟩
  have hb := ordinary_le redY y (show pull redY y b ∈ ordinary redY y from ⟨b,rfl⟩)
  have hd := ordinary_le redY y (show pull redY y c ∈ ordinary redY y from ⟨c,rfl⟩)
  rw [← h] at hb
  constructor
  · intro g hg
    have he := hb.1 g hg
    rw [map_mul,hd.1 g hg] at he
    exact mul_right_cancel₀ hc he
  intro v hv
  have he := hb.2 v hv
  rw [Cartier.field_product,hd.2 v hv,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left hc

theorem invariant_lie (redY : Y.Reductive) (y : Null Y) (a : A) :
    a ∈ normal redY y ↔ ∀ (R : Type) [CommRing R] [Algebra K R]
      (z : Y.Point R), z ∈ (stab redY y).points R → ∀ g : Y.Point R, (g*z).eval a = g.eval a := by
  let := redY.domain
  rw [fractions_lie redY y a]
  constructor
  · rintro ⟨b,c,hc,h⟩ R _ _ z hz g
    exact on_cosets (Y.coneAction redY.smooth) (coneEval y.val y.property) a b c hc h z hz g
  intro h
  let p := (closureAction redY.smooth y.property).orbitAt (atRep y.property)
  have comp (b : Y.Cone) : p (quotient y.property b) = pull redY y b :=
    pulled_lie redY y b
  have he : ∀ {R : Type} [CommRing R] [Algebra K R] (u v : A →ₐ[K] R),
      u.comp p = v.comp p → u a = v a := by
    intro R _ _ u v hov
    let g : Y.Point R := ⟨u⟩
    let k : Y.Point R := ⟨v⟩
    have hd : pos redY y k = pos redY y g := by
      apply AlgHom.ext
      intro b
      rw [pos,pos,AlgHom.comp_apply,AlgHom.comp_apply,← comp]
      exact (DFunLike.congr_fun hov (quotient y.property b)).symm
    have hh := h R (g⁻¹*k) ((pos_cancel redY y g k).mpr hd) g
    rw [mul_inv_cancel_left] at hh
    exact hh.symm
  obtain ⟨b,c,hc,hbc⟩ := Fiber.descend_exact p (cone_model redY.smooth y.property).inj a he
  obtain ⟨b,rfl⟩ := quotient_surjective y.property b
  obtain ⟨c,rfl⟩ := quotient_surjective y.property c
  exact ⟨b,c,mt ((cone_model redY.smooth y.property).ker
    (Y.separating_of_smooth redY.smooth) c).mpr hc,by rw [← comp,← comp];exact hbc⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
