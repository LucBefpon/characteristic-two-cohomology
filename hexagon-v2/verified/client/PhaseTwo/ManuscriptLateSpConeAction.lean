import PhaseTwo.ManuscriptLateSpCone

/-! # Proposition 12.1, the infinitesimal action in symmetric coordinates

On coordinate rings the adjoint action tests g⁻¹Xg. Evaluate it at
g⁻¹, so in Z coordinates this becomes gZgᵀ. Membership in the actual
first Frobenius kernel is checked entry by entry.
-/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Symplectic (value lieIdeal symmetricIdeal)
open Minors (RankRing proj)
open Pf (ordinary)
attribute [local instance] finite
variable [CharP K 2] [Algebra K R]

theorem first_iff (g : (group K n).Point R) :
    (group K n).InFirst g ↔ Pf.First (points K n R g) := by
  have he (i j : Letter n) :
      algebraMap K R ((group K n).ε (entry K n i j)) ^ 2 = (1 : M n R) i j := by
    rw [entry_one,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  constructor
  · intro h i j
    exact (h (entry K n i j)).trans (he i j)
  intro h a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K n) a
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,AlgHom.commutes,AlgHom.commutes,
      Algebra.algebraMap_self_apply]
  | add a b ha hb =>
    rw [map_add,map_add,map_add,map_add,AffineGroup.add_sq K,AffineGroup.add_sq K,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,map_mul,map_mul,map_mul,mul_pow,mul_pow,ha]
    exact congrArg (_ * ·) ((h i.1 i.2).trans (he _ _).symm)

theorem coneZ_point (p : (group K n).Cone →ₐ[K] R) (g : (group K n).Point R) :
    (coneZ K n).map (((group K n).coneAction (smooth K n)).point p g⁻¹) =
      (points K n R g).val * (coneZ K n).map p * (points K n R g).val.transpose := by
  let G := group K n
  rw [coneZ_apply,coneZ_apply,cone_point,adj,inv_inv,tangent_conv,tangent_conv]
  change (points K n R g).val * tangent (G.vector (p.comp G.polyD.restrict)) *
    (points K n R g⁻¹).val * sympJ R n = _
  rw [map_inv]
  change _ * Mat.reverse (points K n R g) * _ = _
  simp only [Mat.reverse,mul_assoc,square,mul_one]
  rfl

theorem coneZ_comp (p : (group K n).Cone →ₐ[K] R) :
    (ordinary K n n).map (p.comp (coordinatesZ K n)) = (coneZ K n).map p :=
  congrArg (fun m : M n (group K n).Cone => m.map p) (coordinatesZ_map K n)

theorem coneZ_fixed (z : RankRing K n n) :
    z ∈ Pf.Fixed K (ordinary K n n) ↔
      coordinatesZ K n z ∈ ((group K n).coneAction (smooth K n)).firstInvariants := by
  let G := group K n
  let X := G.coneAction (smooth K n)
  constructor
  · intro h R _ _ p g hg
    have hi : G.InFirst g⁻¹ := (G.firstSubgroup R).inv_mem hg
    apply h R (p.comp (coordinatesZ K n)) ((X.point p g).comp (coordinatesZ K n))
      (points K n R g⁻¹) ((first_iff _).mp hi)
    rw [coneZ_comp,coneZ_comp]
    simpa only [inv_inv] using coneZ_point p g⁻¹
  intro h R _ _ x y g hg he
  obtain ⟨u,rfl⟩ := (points K n R).surjective g
  have hi : G.InFirst u⁻¹ := (G.firstSubgroup R).inv_mem ((first_iff _).mpr hg)
  let p := x.comp (coneIso K n).symm.toAlgHom
  have hp : p.comp (coordinatesZ K n) = x := AlgHom.ext fun z =>
    congrArg x ((coneIso K n).symm_apply_apply z)
  have hy : (X.point p u⁻¹).comp (coordinatesZ K n) = y := by
    apply ordinary_ext
    rw [coneZ_comp,he,← hp,coneZ_comp]
    exact coneZ_point p u
  rw [← hy,← hp]
  exact h R p u⁻¹ hi

end
end PhaseTwo.ManuscriptLate.Sp
