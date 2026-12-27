import PhaseTwo.SpanUp

/-! # Transformation of the quadratic refinement on short root groups -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {B : Block d W} (D : LineData B)

def LineData.u (i : G.Point K) (t : K) := i * D.r.plus.u t * i⁻¹

omit [Algebra.FiniteType K A] in
theorem LineData.u_inv (i : G.Point K) (t : K) : (D.u i t)⁻¹ = D.u i t := by
  rw [LineData.u,mul_inv_rev,mul_inv_rev,inv_inv,D.r.plus.involution,mul_assoc]

theorem LineData.L_mul (g i : G.Point K) (v : G.lie) :
    D.L (g*i) v = D.L i (localAd g⁻¹ v) := by
  rw [LineData.L,LineData.L,LinearMap.comp_apply,LinearMap.comp_apply,mul_inv_rev,localAd_mul]

omit [Algebra.FiniteType K A] in
theorem LineData.U_mul (g i : G.Point K) : D.U (g*i) = localAd g (D.U i) := localAd_mul _ _ _

theorem LineData.u_U (h : B.sparse) (i : G.Point K) (t : K) :
    localAd (D.u i t) (D.U i) = D.U i := by
  rw [LineData.u,D.pure_shear h,D.origin,zero_smul,zero_smul,smul_zero,smul_zero,
    add_zero,add_zero]

theorem LineData.Q_short (h : B.sparse) (g i : G.Point K) (t : K) (ha : B.short a)
    (hi : Axis D a i) : D.Q (D.u i t*g) = D.Q g + (t * D.L g (D.U i))^2 := by
  have hu : D.U g ∈ orbitSpan D.e := Submodule.subset_span ⟨g,rfl⟩
  have hp := D.span_shear h i t (up_mem d (orbit_stable D.e) hu)
  have hx := D.pure_shear h i g t
  change localAd (D.u i t) (D.U g) = _ at hx
  change localAd (D.u i t) (up d (D.U g)) = _ at hp
  rw [LineData.Q,D.L_mul,D.u_inv,D.U_mul,hx,map_add (up d),map_add (up d),map_smul (up d),
    map_smul (up d),map_smul (up d),map_smul (up d),D.up_h,smul_zero,smul_zero,add_zero]
  rcases (d.mem_signedRoots _).mp (B.signed ha.1) with hr|hr
  · have hz : D.L i (up d (D.U g)) = 0 := by
      rw [hi.neg,up_other _ _ (B.sign.asymmetric hr),map_zero]
    rw [up_pos hr hi.pos,map_add,hp,hz,zero_smul,zero_smul,smul_zero,smul_zero,add_zero,
      add_zero,map_smul,map_smul,D.u_U h,map_add,map_smul,map_smul,D.symmetric i g,
      smul_eq_mul,smul_eq_mul,mul_pow,pow_two (D.L g (D.U i))]
    rfl
  have hz : D.L i (up d (D.U g)) = D.L i (D.U g) := by
    rw [hi.neg (up d _),up_weight _ _ hr,← hi.neg]
  have hn : a ∉ d.roots := fun ha => B.sign.asymmetric ha hr
  rw [up_not hn hi.pos,smul_zero,smul_zero,add_zero,hp,map_add,map_add,map_smul,map_smul,
    D.L_h h,smul_zero,smul_zero,add_zero,hz,map_smul,map_smul,D.symmetric i g,
    smul_eq_mul,smul_eq_mul,mul_pow,pow_two (D.L g (D.U i))]
  rfl

end
end PhaseTwo.Span
