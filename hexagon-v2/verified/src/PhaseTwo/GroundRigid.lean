import PhaseTwo.GroundGrade
import AstraSprint.Grading

/-!
# Rigidity at the identity for maps out of the nullcone

A homogeneous equivariant infinitesimal displacement of the constant
map to the identity has degree at most one. At the dense cascade vector
the corresponding Lie vector is fixed by its stabilizer. The two
possible cocharacter degrees are then the ones in the affine formula
for this fixed space.
-/
namespace PhaseTwo.Ground
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Splitting Polynomial
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data}

theorem fixed_high_zero (red : G.Reductive) (r : d.CascadeParameters)
    {m : ℕ} (hm : 1 < m) (v : G.lie)
    (hf : ∀ g : G.Point K, localAd g r.X = r.X → localAd g v = v)
    (hs : ∀ z : Kˣ, localAd (F.T.τ (cocharacter d.η z))⁻¹ v = (z : K)^(2*m) • v) :
    v = 0 := by
  obtain ⟨a,b,_,he⟩ := AstraSprint.Grading.affine_eta red r hf
  apply Subtype.ext
  apply Dual.ext
  intro t
  let l := G.jetCovector t
  have hp : X^(2*m) * C (l v) = C (l a) + X^2 * C (l b) := by
    apply poly_units_ext
    intro z
    have hz := congrArg l ((hs z).symm.trans (he z))
    rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at hz
    simp only [eval_mul,eval_X,eval_C,eval_pow,eval_add]
    exact hz
  have ht := congrArg (fun p : K[X] => p.coeff (2*m)) hp
  change l v = 0
  simpa only [coeff_mul_C,coeff_X_pow,coeff_add,coeff_C,ite_true,
    ite_eq_right (show 2*m ≠ 0 by omega),ite_eq_right (show 2*m ≠ 2 by omega),
    one_mul,zero_mul,add_zero] using ht

def Displacement (s : G.Smooth) (m : ℕ) (D : A →ₗ[K] G.Cone) : Prop :=
  (∀ a b, D (a*b) = G.ε a • D b + G.ε b • D a) ∧
  (∀ g : G.Point K, ∀ a, D ((conjugate g).pull a) = (G.coneAction s).act g (D a)) ∧
  ∀ a, D a ∈ G.coneDegree m

theorem displacement_at (red : G.Reductive) (r : d.CascadeParameters)
    (hx : G.rsq r.X = 0) {m : ℕ} (hm : 1 < m)
    {D : A →ₗ[K] G.Cone} (hD : Displacement red.smooth m D) :
    ∀ a, coneEval r.X hx (D a) = 0 := by
  let u := Dual.ofLin G ((coneEval r.X hx).toLinearMap.comp D)
  have hu : u ∈ G.lie := by
    apply (G.mem_lie _).mpr
    intro a b
    change coneEval r.X hx (D (a*b)) = G.ε a * coneEval r.X hx (D b) +
      G.ε b * coneEval r.X hx (D a)
    rw [hD.1,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  let v : G.lie := ⟨u,hu⟩
  have ht (g : G.Point K) (y : G.lie) (hy : G.rsq y = 0) (he : localAd g r.X = y) (a : A) :
      (localAd g v).val.lin a = coneEval y hy (D a) := by
    change coneEval r.X hx (D ((conjugate g⁻¹).pull a)) = _
    rw [hD.2.1,coneEval_translate red.smooth r.X hx g hy he,AlgHom.comp_apply]
  have hf (g : G.Point K) (hg : localAd g r.X = r.X) : localAd g v = v :=
    Subtype.ext (Dual.ext (ht g r.X hx hg))
  have hs (z : Kˣ) : localAd (F.T.τ (cocharacter d.η z))⁻¹ v = (z : K)^(2*m) • v := by
    apply Subtype.ext
    apply Dual.ext
    intro a
    have hz : localAd (F.T.τ (cocharacter d.η z))⁻¹ r.X = ((↑(z^2) : K) • r.X) := by
      rw [(r.formulas red).scale,Units.val_pow_eq_pow_val]
    rw [ht _ _ (rsq_smul_zero G _ hx) hz,coneEval_smul G (z^2) r.X hx,
      coneDilation_coneDegree G _ (hD.2.2 a),map_smul,Units.val_pow_eq_pow_val,← pow_mul]
    rfl
  have hv := fixed_high_zero red r hm v hf hs
  intro a
  change v.val.lin a = 0
  rw [hv]
  rfl

theorem displacement_zero (red : G.Reductive) {m : ℕ} (hm : 1 < m)
    {D : A →ₗ[K] G.Cone} (hD : Displacement red.smooth m D) : ∀ a, D a = 0 := by
  let := red.domain
  obtain ⟨_,⟨p⟩⟩ := G.scheme_pair_exists red
  obtain ⟨d⟩ := p.has_data red
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨_,hx,_,o⟩ := (d.orbits red).manuscript r
  intro a
  apply o.lie.locus_embedding
  rw [map_zero]
  apply G.separating_of_smooth red.smooth
  intro g
  rw [orbitAt_eval,map_zero,← hD.2.1]
  exact displacement_at red r hx hm hD _

end
end PhaseTwo.Ground
