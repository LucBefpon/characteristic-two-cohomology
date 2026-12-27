import PhaseTwo.SpanFlatLog

/-! # A square root of an adjoint coefficient excludes a long root tangent -/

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


variable {B : Block d W} (D : LongData B)

theorem LongData.rank_one (t : K) : localAd (D.r.plus.u t) D.f =
    D.f + t • D.r.corootTangent + t^2 • D.e := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  have hhi : ∀ i : ℕ, 2 < i → D.r.plus.term D.f i = 0 := by
    intro i hi
    apply rank.support.multiple hd D.peak.root (i-1) (by omega)
    have he : -D.a + (i : ℤ) • D.a = ((i-1 : ℕ) : ℤ) • D.a := by
      rw [show ((i-1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega,sub_smul,one_smul,sub_eq_add_neg,add_comm]
    rw [← he]
    exact D.r.plus.term_weight D.f_weight _
  have ht : D.r.plus.term D.f 2 = D.e :=
    (CharTwo.Extension.FixedVectorOrbit.root_plus_term_two_minus rank.support hd rank
      D.r D.peak.root).1
  rw [CharTwo.Extension.FixedVector.parameter_expansion_exact D.r.plus D.f 2 hhi,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,pow_zero,one_smul,
    pow_one,Parameter.term_zero,Parameter.term_one,ht]
  rw [show G.model.ad D.f D.r.plus.vector = D.r.corootTangent from D.r.coroot_bracket D.peak.root]

theorem LongData.rank_value (t : K) :
    (D.r.plus.u t).eval (D.coefficient D.r.n D.r.n * D.coefficient 1 D.r.n) = t^2 := by
  have hz := neg_ne_zero.mpr ((d.positive _).mp D.peak.root).1
  have h₀ : D.φ D.r.corootTangent = 0 := by
    rw [LongData.φ,LinearMap.comp_apply,d.weightProj_other hz
      (F.T.tangent_weight_zero D.r.coroot_mem),map_zero]
  have h₁ : D.L D.r.n D.r.corootTangent = 0 := by
    rw [LongData.L,LinearMap.comp_apply,D.r.inv,LongData.φ,LinearMap.comp_apply,
      D.proj,d.weightProj_other ((d.positive _).mp D.peak.root).1 (F.T.tangent_weight_zero D.r.coroot_mem),map_zero,map_zero]
  have h₂ : D.L D.r.n D.f = 0 := by
    have he := congrArg (localAd D.r.n⁻¹) D.flip
    rw [← localAd_mul,inv_mul_cancel,localAd_one] at he
    rw [LongData.L,LinearMap.comp_apply,← he,D.φ_e]
  have h₃ : D.L D.r.n D.e = 1 := by
    rw [LongData.L,LinearMap.comp_apply,D.r.inv,D.flip,D.φ_f]
  rw [map_mul,D.eval,D.eval,LongData.pair,LongData.pair,D.U_mul (D.r.plus.u t),
    LongData.U,D.flip,D.rank_one]
  have hh : D.L 1 = D.φ := by ext v; rw [LongData.L,LinearMap.comp_apply,inv_one,localAd_one]
  simp only [hh,map_add,map_smul,h₃,h₂,h₁,D.φ_f,D.φ_e,h₀,smul_eq_mul,mul_zero,add_zero,
    zero_add,mul_one]

theorem LongData.square_root (hf : B.flat) :
    ∃ r : A, D.coefficient D.r.n D.r.n * D.coefficient 1 D.r.n = r^2 ∧
      D.r.plus.vector.val.lin r = 1 := by
  have hh : F.T.Weight (-D.a) (D.U D.r.n) := by rw [LongData.U,D.flip]; exact D.f_weight
  have h := D.log hf (B.long_neg D.peak.long) hh
  obtain ⟨r,hr⟩ := ((h D.r.n).mul (h 1)).square B.red
    (fun v hv => by rw [F.T.dChar_add hv,twice K])
  have he : D.r.plus.path.eval r = X := by
    apply Polynomial.funext
    intro t
    have h' := D.rank_value t
    rw [hr,map_pow] at h'
    rw [← Point.specializeAt_eval,Parameter.path_at,eval_X]
    exact frobenius_inj K 2 h'
  exact ⟨r,hr,by rw [Parameter.vector_apply,he,coeff_X_one]⟩

variable {red : G.Reductive} (P : Packet red d x) (C : Block d (orbitSpan x.val))

include P in
theorem Packet.flat (h : C.flat) : ¬ Active F (groupTangent (expPoint red x).val) C.z := by
  obtain ⟨D⟩ := long_data C
  obtain ⟨r,hr,he⟩ := D.square_root h
  intro hz
  have ha := ((C.long_move C.z_long D.peak.long).active (orbit_group_stable _)).mp hz
  have hm := ha.mem red d ((d.positive _).mp D.peak.root).1 D.r.plus.vector_weight
  have hz' : D.r.plus.vector.val.lin r = 0 := by
    apply hm
    rintro _ ⟨g,rfl⟩
    let m := g*(expPoint red x).val*g⁻¹
    have hc : IsConj (expPoint red x).val m := isConj_iff.mpr ⟨g,rfl⟩
    have hx := congrArg m.eval hr
    rw [map_mul,D.eval,P.alternating D h hc,zero_mul,map_pow] at hx
    exact eq_zero_of_pow_eq_zero hx.symm
  exact one_ne_zero (he.symm.trans hz')

end
end PhaseTwo.Span
