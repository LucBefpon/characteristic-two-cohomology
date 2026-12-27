import PhaseTwo.ManuscriptOrbitLieAdd

/-!
# Right translation by an infinitesimal group element

We compute the infinitesimal right action on every regular function
and its effect on linear coordinates of the chosen Lie orbit.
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

def LinearPoint (v : Y.lie) (c : R) (g : Y.Point R) : Prop :=
  ∀ a : A, g.eval a - (1 : Y.Point R).eval a = v.val.lin a • c

theorem linear_element [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (redY : Y.Reductive) (v : Y.lie) {c : R} (hc : c^2 = 0) :
    ∃ g : Y.Point R, LinearPoint v c g := by
  have h : v ∈ tangent (closed ⊤) := by
    intro b hb
    have he : b = 0 := Y.separating_of_smooth redY.smooth fun y => by
      rw [hb _ (Subgroup.mem_top _),map_zero]
    rw [he,map_zero]
  obtain ⟨g,_,hg⟩ := linear_point h hc
  exact ⟨g,hg⟩

variable {c : R}

theorem LinearPoint.translate (hg : LinearPoint v c g) (h : Y.Point R) (a : A) :
    (h*g).eval a = h.eval a + h.eval (Cartier.field Y v a) * c := by
  have ha : h.eval a = productMap h.eval (1 : Y.Point R).eval (Y.Δ a) := by
    rw [← Point.mul_eval,mul_one]
  rw [Point.mul_eval,ha]
  change _ = _ + h.eval (Bar.FiniteGroup.slice v.val.lin (Y.Δ a)) * c
  generalize Y.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    simp only [map_add,hs,ht]
    ring
  | tmul b d =>
    rw [productMap_apply_tmul,productMap_apply_tmul,Bar.FiniteGroup.slice_simple,map_smul,
      sub_eq_iff_eq_add.mp (hg d),Algebra.smul_def,Algebra.smul_def]
    ring

open _root_.PhaseTwo.ManuscriptLate.ConeDescent

variable [CharP K 2] [Algebra.FiniteType K A] {redY : Y.Reductive} {y : Null Y}

def linearValue (redY : Y.Reductive) (y : Null Y) (b : Module.Dual K Y.lie) : A :=
  pull redY y (Y.polyD.restrict (Y.model.linear b))

theorem differential (redY : Y.Reductive) (y : Null Y) (v : Y.lie) (b : Module.Dual K Y.lie) :
    v.val.lin (linearValue redY y b) = b (Y.model.ad y.val v) := by
  obtain ⟨a,rfl⟩ := Y.jetCovector_surjective b
  rw [linearValue,← Y.linearJet_apply,pull,← Cartier.tangent_inv,← orbitDifferential_inverse,
    coneDifferential_linear]
  rfl

theorem LinearPoint.diff (hg : LinearPoint v c g) (redY : Y.Reductive) (y : Null Y)
    (b : Module.Dual K Y.lie) :
    LieTranslation.diff redY y g b = b (Y.model.ad y.val v) • c := by
  change g.eval (linearValue redY y b) - (1 : Y.Point R).eval (linearValue redY y b) = _
  rw [hg _,differential]

theorem LinearPoint.kernel (hg : LinearPoint v c g) (hc : c^2 = 0)
    (hk : π.tangent (Y.model.ad y.val v) = 0) (redY : Y.Reductive) :
    KernelOne π (LieTranslation.diff redY y g) := by
  exact ⟨fun f => by rw [hg.diff,LinearMap.comp_apply,hk,map_zero,zero_smul],
    fun f => by rw [hg.diff,Algebra.smul_def,mul_pow,hc,mul_zero]⟩

end PhaseTwo.ManuscriptOrbit.LieTranslation
