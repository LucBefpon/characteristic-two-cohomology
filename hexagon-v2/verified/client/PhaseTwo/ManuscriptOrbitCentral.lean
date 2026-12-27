import PhaseTwo.ManuscriptOrbitCentralTorus
import PhaseTwo.RepJointDegree
import CharTwo.VertexOrbitCascade

/-!
# Central translations preserve the reduced involution locus

Conjugation realizes the translation of a longest representative over
a free extension. Testing individual coefficients over the ground field
extends the resulting vanishing along the dense orbit.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Rep
open Algebra.TensorProduct
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K} {z : G.Point R}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem coefficient_translate (z : G.Point R) (a : A) (l : R →ₗ[K] K) (g : G.Point K) :
    g.eval (slice (l.comp z.eval.toLinearMap) (G.Δ a)) = l ((z * base R g).eval a) := by
  rw [Point.mul_eval]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add b c hb hc => rw [map_add,map_add,hb,hc,map_add,map_add]
  | tmul b c =>
    rw [slice_tmul,map_smul,productMap_apply_tmul]
    change l (z.eval b) * g.eval c = l (z.eval b * algebraMap K R (g.eval c))
    rw [mul_comm (z.eval b),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem translate_conjugates (hs : Semisimple G) (hc : SimplyConnected G)
    (o : d.Opposes) (p : d.Representative) (hz : z ∈ SchemeCenter.points G R)
    (h₂ : z^2 = 1) {a : A} (ha : Inversion.restrict G.σ a = 0) (g : G.Point K) :
    (z * base R (g * p.n * g⁻¹)).eval a = 0 := by
  obtain ⟨S,_,_,_,ht,hu,_,b,hb⟩ := central_conjugate hs hc o p hz h₂
  let u := IsScalarTower.toAlgHom K R S
  have hcen := Subgroup.mem_center_iff.mp (hz S u) (base S g)
  have he : Point.extend u (z * base R (g * p.n * g⁻¹)) =
      base S g * b * base S p.n * (base S g * b)⁻¹ := by
    rw [map_mul,extend_base,base_mul,base_mul,base_inv,← mul_assoc,← mul_assoc,← hcen,
      mul_assoc (base S g) _ (base S p.n),show u = _ from rfl,hb,mul_inv_rev]
    simp only [mul_assoc]
  have hi : p.n^2 = 1 := by rw [sq]; exact inv_eq_iff_mul_eq_one.mp p.inv
  have e := DFunLike.congr_fun (involution_orbit_test p.n hi hs.reductive.smooth
    (base S g * b)) a
  apply hu
  rw [map_zero]
  change (Point.extend u (z * base R (g * p.n * g⁻¹))).eval a = 0
  rw [he,← e,AlgHom.comp_apply,ha,map_zero]

theorem central_translation (hs : Semisimple G) (hc : SimplyConnected G)
    (hz : z ∈ SchemeCenter.points G R) (h₂ : z^2 = 1) (g : G.Point K) (hg : g^2 = 1) :
    ∃ u : G.Involutions →ₐ[K] R,
      u.comp (Inversion.restrict G.σ) = (z * Point.extend (Algebra.ofId K R) g).eval := by
  let red := hs.reductive
  let := red.domain
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨hn,_,horb,_⟩ := r.manuscript red
  let p : d.Representative :=
    ⟨r.n,inv_eq_iff_mul_eq_one.mpr (by rw [← sq,hn]),
      (r.formulas red).opposite,(r.formulas red).representative⟩
  have h (a : A) (ha : Inversion.restrict G.σ a = 0) : (z * base R g).eval a = 0 := by
    by_contra hne
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K hne
    let b := slice (l.comp z.eval.toLinearMap) (G.Δ a)
    have hb : Inversion.restrict G.σ b = 0 := by
      apply orbit_separates red.smooth horb.group.locus_embedding
      intro x
      have he := DFunLike.congr_fun (involution_orbit_test r.n hn red.smooth x) b
      refine he.trans ?_
      change (x * p.n * x⁻¹).eval (slice (l.comp z.eval.toLinearMap) (G.Δ a)) = 0
      rw [coefficient_translate,translate_conjugates hs hc ((rank.spaces hd).opposition rank.central)
        p hz h₂ ha,map_zero]
    have he := congrArg (involutionEval g hg) hb
    rw [involutionEval_restrict,map_zero,show b = _ from rfl,coefficient_translate,hl] at he
    exact one_ne_zero he
  exact ⟨Ideal.Quotient.liftₐ _ (z * base R g).eval
    (fun a ha => h a (Ideal.Quotient.eq_zero_iff_mem.mpr ha)),rfl⟩

end PhaseTwo.ManuscriptOrbit
