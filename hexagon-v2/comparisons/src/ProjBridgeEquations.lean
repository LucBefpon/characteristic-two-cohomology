import ProjBridgeOverlaps

/-! Affine charts cut out by one system of homogeneous equations.
Homogenization is expressed by equality under every map taking Xᵢ
to 1. This includes maps into rings with nilpotents. -/
noncomputable section
namespace ProjBridge
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K E ι : Type} [Field K] [Field E] [Algebra K E]

theorem homogenize (i : ι) (f : MvPolynomial ι K) :
    ∃ (n : ℕ) (g : MvPolynomial ι K), g.IsHomogeneous n ∧
      ∀ (B : Type) [CommRing B] (v : MvPolynomial ι K →+* B), v (X i) = 1 → v f = v g := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨0,C r,isHomogeneous_C _ r,fun _ _ _ _ => rfl⟩
  | add f g hf hg =>
    obtain ⟨m,u,hm,hu⟩ := hf
    obtain ⟨n,v,hn,hv⟩ := hg
    have hX (d : ℕ) : (X i ^ d : MvPolynomial ι K).IsHomogeneous d := by
      simpa only [one_mul] using (isHomogeneous_X K i).pow d
    refine ⟨m+n,u * X i ^ n + X i ^ m * v,(hm.mul (hX n)).add ((hX m).mul hn),?_⟩
    intro B _ w hw
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,hw,one_pow,one_pow,mul_one,one_mul,
      hu B w hw,hv B w hw]
  | mul_X f j hf =>
    obtain ⟨n,g,hn,hg⟩ := hf
    exact ⟨n+1,g * X j,hn.mul (isHomogeneous_X K j),fun B _ w hw =>
      by rw [map_mul,map_mul,hg B w hw]⟩

theorem eval_scale {A : Type} [CommRing A] [Algebra K A] {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n)
    (c : A) (x : ι → A) : aeval (c • x) f = c ^ n * aeval x f := by
  rw [aeval_def,aeval_def,eval₂_eq_eval_map,eval₂_eq_eval_map]
  exact (hf.map (algebraMap K A)).eval_smul c x

namespace Coordinates
variable {T : ι → Subalgebra K E} (p : Coordinates T)

def equations : Set (MvPolynomial ι K) := {f | (∃ n, f.IsHomogeneous n) ∧ aeval p.x f = 0}

def chartIdeal (i : ι) : Ideal (MvPolynomial ι K) :=
  Ideal.span (insert (X i - 1) p.equations)

def chartMap (i : ι) : MvPolynomial ι K →ₐ[K] T i := aeval (p.ratioElem i)

theorem chart_val (i : ι) (f : MvPolynomial ι K) :
    (p.chartMap i f : E) = aeval (fun j => p.x j / p.x i) f :=
  comp_aeval_apply (p.ratioElem i) (T i).val f

theorem chart_surj (i : ι) : Function.Surjective (p.chartMap i) := by
  intro z
  have he : z.val ∈ (aeval (R := K) (fun j => p.x j / p.x i)).range := by
    rw [aeval_range,← p.affines i]
    exact z.property
  obtain ⟨f,hf⟩ := he
  exact ⟨f,Subtype.ext ((p.chart_val i f).trans hf)⟩

theorem chart_omitted (i : ι) : p.chartMap i (X i) = 1 := by
  apply Subtype.ext
  rw [p.chart_val,aeval_X,div_self (p.nz i),Subalgebra.coe_one]

theorem chart_homogeneous (i : ι) {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    (p.chartMap i f : E) = (p.x i)⁻¹ ^ n * aeval p.x f := by
  have hx : (fun j => p.x j / p.x i) = (p.x i)⁻¹ • p.x := by
    funext j
    exact (div_eq_inv_mul _ _)
  rw [p.chart_val,hx,eval_scale hf]

theorem chart_vanish (i : ι) {n : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous n) :
    p.chartMap i f = 0 ↔ aeval p.x f = 0 := by
  rw [← Subtype.val_inj, Subalgebra.coe_zero, p.chart_homogeneous i hf,
    mul_eq_zero, or_iff_right (pow_ne_zero n (inv_ne_zero (p.nz i)))]

theorem chart_kernel (i : ι) : RingHom.ker (p.chartMap i) = p.chartIdeal i := by
  apply le_antisymm
  · intro f hf
    let v := Ideal.Quotient.mk (p.chartIdeal i)
    have hv : v (X i) = 1 := by
      rw [← sub_eq_zero, ← map_one v, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    obtain ⟨n,g,hg,eg⟩ := homogenize i f
    have hz : p.chartMap i g = 0 := (eg _ (p.chartMap i).toRingHom (p.chart_omitted i)).symm.trans hf
    have hu : g ∈ p.chartIdeal i :=
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨⟨n,hg⟩,(p.chart_vanish i hg).mp hz⟩)
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((eg _ v hv).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hu))
  · apply Ideal.span_le.mpr
    rintro f (rfl | ⟨⟨n,hf⟩,he⟩)
    · change p.chartMap i (X i - 1) = 0
      rw [map_sub,p.chart_omitted,map_one,sub_self]
    · exact (p.chart_vanish i hf).mpr he

def chartEquiv (i : ι) : (MvPolynomial ι K ⧸ p.chartIdeal i) ≃ₐ[K] T i :=
  (Ideal.quotientEquivAlgOfEq K (p.chart_kernel i).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (p.chart_surj i))

theorem chartEquiv_mk (i : ι) (f : MvPolynomial ι K) :
    p.chartEquiv i (Ideal.Quotient.mk _ f) = p.chartMap i f := rfl

end Coordinates
end ProjBridge
end
