import PhaseTwo.ManuscriptOrbitLieCorrTorus

/-!
# First-order commutators with the fixed torus

Every linear functional on the displacement modulo the square of the
current ideal gives a Lie vector. If the commutators lie in the
stabilizer, this vector belongs to the sum of the Lie algebras of
the moving Levi and the reduced stabilizer.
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

def relative (f : Y.Point K) (g : Y.Point R) : Y.Point R :=
  g⁻¹ * (conjugate f⁻¹).point g

theorem relative_eq (f : Y.Point K) (g : Y.Point R) :
    relative f g = g⁻¹ * (base R f * g * (base R f)⁻¹) := by
  rw [relative,conjugate_point,base_inv,inv_inv]

theorem relative_extend (f : Y.Point K) (g : Y.Point R) (e : R →ₐ[K] S) :
    Point.extend e (relative f g) = relative f (Point.extend e g) := by
  rw [relative,map_mul,map_inv]
  rfl

theorem relative_jet (h : reduce I g = 1) (f : Y.Point K) (a : A) :
    jet I (relative f g) a = jet I g ((conjugate f⁻¹).pull a) - jet I g a := by
  have hc : reduce I (relative f g) = 1 := by
    change Point.extend (Ideal.Quotient.mkₐ K I) _ = _
    rw [relative_extend]
    change relative f (reduce I g) = _
    rw [h,relative,map_one,inv_one,one_mul]
  have hm := jet_mul h hc a
  rw [relative, mul_inv_cancel_left] at hm
  have he : jet I ((conjugate f⁻¹).point g) a = jet I g ((conjugate f⁻¹).pull a) := by
    rw [jet_apply,jet_apply,← Hom.point_eval,← Hom.point_eval,map_one]
  rw [← he,hm,add_sub_cancel_left]
  rfl

def adjusted (T : Y.Torus r) (U : Y.SubgroupEquations) (g : Y.Point R) : Prop :=
  ∀ f ∈ T.τ.range, relative f g ∈ U.points R

theorem adjusted.extend (h : adjusted T U g) (e : R →ₐ[K] S) :
    adjusted T U (Point.extend e g) := fun f hf => (relative_extend f g e) ▸ U.extend e _ (h f hf)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem coefficient (redY : Y.Reductive) (ht : T.τ.range ≤ J)
    (hu : tangent U ≤ joint (T.central ⊤) J) (hx : reduce I g = 1) (hg : adjusted T U g)
    (l : Module.Dual K (R ⧸ I^2)) :
    ∃ v ∈ joint (T.central ⊤) J, ∀ a, v.val.lin a = l (jet I g a) := by
  let v := Dual.ofLin Y (l.comp (jet I g))
  have hv : v ∈ Y.lie := by
    intro a b
    change l (jet I g (a*b)) = Y.ε a * l (jet I g b) + Y.ε b * l (jet I g a)
    rw [jet_derivation hx a b,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine ⟨⟨v,hv⟩,joint_of_diff redY ht ?_,fun _ => rfl⟩
  intro f hf
  have hc : reduce I (relative f g) = 1 := by
    rw [relative_eq,map_mul,map_inv,map_mul,map_mul,map_inv,hx,inv_one,mul_one,
      mul_inv_cancel,one_mul]
  obtain ⟨u,hu',he⟩ := jet_functional hc (hg f hf) l
  apply hu
  convert hu' using 1
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [he,relative_jet hx,map_sub]
  rfl

end PhaseTwo.ManuscriptOrbit.LieTranslation
