import PhaseTwo.SpanLongPeak

/-! # The symmetric coefficient for a highest long root -/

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

variable {B : Block d W}

open CharTwo.Extension.Rigidity

structure LongData (B : Block d W) where
  a : F.P
  peak : LongPeak B a
  r : d.Root a
  plus : r.plus.vector ≠ 0
  ℓ : Module.Dual K G.lie
  norm : ℓ r.minus.vector = 1

theorem long_data (B : Block d W) : Nonempty (LongData B) := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  obtain ⟨a,h⟩ := long_peak B
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K ((rank.spaces hd).minus_nonzero h.root)
  exact ⟨⟨a,h,_,(rank.spaces hd).plus_nonzero h.root,_,hf⟩⟩

variable (D : LongData B)

def LongData.e := D.r.plus.vector
def LongData.f := D.r.minus.vector
def LongData.φ := D.ℓ.comp (d.weightProj (-D.a))

omit [Algebra.FiniteType K A] in
theorem LongData.e_weight : F.T.Weight D.a D.e := D.r.plus.vector_weight

omit [Algebra.FiniteType K A] in
theorem LongData.f_weight : F.T.Weight (-D.a) D.f := D.r.minus.vector_weight

theorem LongData.e_core : D.e ∈ B.total := B.total_line D.peak.long.1 D.e_weight

theorem LongData.f_core : D.f ∈ B.total :=
  B.total_line (B.neg D.peak.long.1) D.f_weight

omit [Algebra.FiniteType K A] in
theorem LongData.flip : localAd D.r.n D.e = D.f :=
  CharTwo.Extension.FixedVector.localAd_parameter_vector_inv (Root.n_sq D.r)
    (Root.n_conj_plus D.r D.peak.root)

theorem LongData.proj (v : G.lie) :
    d.weightProj (-D.a) (localAd D.r.n v) = localAd D.r.n (d.weightProj D.a v) := by
  rw [← d.adSplit.sum_proj v,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let y := d.weightProj b v
  change d.weightProj (-D.a) (localAd D.r.n y) = localAd D.r.n (d.weightProj D.a y)
  have h : F.T.Weight b y := d.weightProj_weight _ _
  have k := D.r.implements.adjoint h
  by_cases hb : D.a = b
  · rw [← hb] at h k
    rw [d.reflection_neg _ D.peak.root] at k
    rw [d.weightProj_same k,d.weightProj_same h]
  have he : -D.a ≠ d.rootReflection D.a b := by
    intro he
    apply hb
    have h' := congrArg (d.rootReflection D.a) he
    rw [map_neg,d.reflection_neg _ D.peak.root,neg_neg,
      CharTwo.Extension.FixedVector.reflection_involutive D.peak.root] at h'
    exact h'
  rw [d.weightProj_other he k,d.weightProj_other hb h,map_zero]

theorem LongData.φ_f : D.φ D.f = 1 := by
  rw [LongData.φ,LinearMap.comp_apply,d.weightProj_same D.f_weight]
  exact D.norm

theorem LongData.φ_e : D.φ D.e = 0 := by
  have hn : -D.a ≠ D.a := fun h =>
    B.sign.asymmetric D.peak.root (by rw [h]; exact D.peak.root)
  rw [LongData.φ,LinearMap.comp_apply,d.weightProj_other hn D.e_weight,map_zero]

theorem LongData.cell (u : G.Point K) (hu : u ∈ B.longSide D.e (-D.a))
    (t : TorusPoints K F.rank) (v : G.Point K) (hv : v ∈ B.longSide D.f D.a) :
    D.φ (localAd (u * F.T.τ t * v * D.r.n) D.e) =
      D.φ (localAd (u * F.T.τ t * v * D.r.n)⁻¹ D.e) := by
  have hu' := (B.longSide D.e (-D.a)).inv_mem hu
  have hv' := (B.longSide D.f D.a).inv_mem hv
  rw [localAd_mul,D.flip,localAd_mul,hv.1,localAd_mul,D.f_weight,mul_inv_rev,
    D.r.inv,mul_inv_rev,mul_inv_rev,localAd_mul,localAd_mul,localAd_mul,hu'.1,
    ← map_inv,D.e_weight,character_inv,← character_neg]
  rw [LongData.φ,LinearMap.comp_apply,LinearMap.comp_apply,
    hu.2 _ (B.total.smul_mem _ D.f_core),D.proj,hv'.2 _ (B.total.smul_mem _ D.e_core),
    map_smul (d.weightProj D.a),map_smul (d.weightProj (-D.a)),d.weightProj_same D.e_weight,
    d.weightProj_same D.f_weight,map_smul (localAd D.r.n),D.flip]

theorem LongData.symm (g : G.Point K) :
    D.φ (localAd g D.e) = D.φ (localAd g⁻¹ D.e) := by
  let := B.red.domain
  let f := localOrbit D.e (G.model.linear D.φ)
  let k := G.regularR D.r.n (f-G.σ f)
  have hk (y : G.Point K) : y.eval k = D.φ (localAd (y*D.r.n) D.e) -
      D.φ (localAd (y*D.r.n)⁻¹ D.e) := by
    rw [show y.eval k = (y*D.r.n).eval (f-G.σ f) from G.regular_right _ _ _,
      map_sub,← Point.inv_eval]
    simp only [f,localOrbit_eval,G.model.atVector_linear]
  have hz : k = 0 := by
    apply (D.peak.dense D.e_weight D.f_weight).dense
    rintro _ ⟨u,hu,t,v,hv,rfl⟩
    rw [hk,D.cell u hu t v hv,sub_self]
  have h := hk (g*D.r.n⁻¹)
  rw [hz,map_zero,inv_mul_cancel_right] at h
  exact sub_eq_zero.mp h.symm


def LongData.U (i : G.Point K) := localAd i D.e
def LongData.L (i : G.Point K) := D.φ.comp (localAd i⁻¹)

theorem LongData.U_mem (i : G.Point K) : D.U i ∈ B.total := B.total_stable _ D.e_core

theorem LongData.symmetric (i j : G.Point K) : D.L i (D.U j) = D.L j (D.U i) := by
  simp only [LongData.U,LongData.L,LinearMap.comp_apply,← localAd_mul]
  rw [D.symm,mul_inv_rev,inv_inv]



theorem LongData.L_mul (g i : G.Point K) (v : G.lie) :
    D.L (g*i) v = D.L i (localAd g⁻¹ v) := by
  rw [LongData.L,LongData.L,LinearMap.comp_apply,LinearMap.comp_apply,mul_inv_rev,localAd_mul]

omit [Algebra.FiniteType K A] in
theorem LongData.U_mul (g i : G.Point K) : D.U (g*i) = localAd g (D.U i) := localAd_mul _ _ _


end
end PhaseTwo.Span
