import LeviCheck.PowerGraded

/-!
# Constancy on the fibers of the highest-orbit cone

For an induced section of weight `μ`, an eigenvector for the left torus of
weight `ν` transforms under conjugation by `μ - ν`. Over the point at the
identity the translated minors are unchanged by conjugation. Integrality
therefore forces every off-top value to vanish. This avoids a separate
classification of stabilizers in the projective orbit.
-/

namespace LeviCheck.Power

noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Highest CharTwo.Lattice CharTwo.Symbol Polynomial
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {μ : F.P}
  {x y r : A} {m n q : ℕ}

variable {u v : G.Point K} {a b : K}

/-- Equality of all degree-one generators evaluated at two points of
`G × 𝔸¹`. The affine coordinate records the degree. -/
def Rel (r : A) (u v : G.Point K) (a b : K) : Prop :=
  ∀ g : G.Point K, G.regular (G.regularL g r) u * a = G.regular (G.regularL g r) v * b

namespace Rel

theorem translate (h : Rel r u v a b) (k : G.Point K) : Rel r (k*u) (k*v) a b := by
  intro g
  have ht := h (k⁻¹*g)
  rwa [G.regular_left,G.regular_left,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,
    ← G.regular_left,← G.regular_left] at ht

theorem piece_eval (h : Rel r u v a b) (hx : x ∈ piece G r m) :
    G.regular x u * a^m = G.regular x v * b^m := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero,Pi.zero_apply,Pi.zero_apply,zero_mul,zero_mul]
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add,Pi.add_apply,Pi.add_apply,add_mul,add_mul,h₁,h₂]
  | smul _ _ _ h₁ =>
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc,mul_assoc,h₁]
  | mem _ hx =>
    obtain ⟨g,rfl⟩ := hx
    have he := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
      (fun i _ => h (g i))
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
    change u.eval (∏ i, G.regularL (g i) r) * a^m =
      v.eval (∏ i, G.regularL (g i) r) * b^m
    rw [map_prod,map_prod]
    exact he

end Rel

def evalAt (u : G.Point K) (a : K) : A[X] →ₐ[K] K :=
  eval₂AlgHom u.eval a (fun _ => Commute.all _ _)

theorem evalAt_C (u : G.Point K) (a : K) (x : A) : evalAt u a (C x) = G.regular x u := by
  rw [evalAt,eval₂AlgHom_apply,eval₂_C]
  rfl

theorem evalAt_X (u : G.Point K) (a : K) : evalAt u a X = a := by
  rw [evalAt,eval₂AlgHom_apply,eval₂_X]

theorem Rel.on_algebra (h : Rel r u v a b) {p : A[X]} (hp : p ∈ (ray G r).algebra) :
    evalAt u a p = evalAt v b p := by
  rw [p.as_sum_range_C_mul_X_pow,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,evalAt_C,evalAt_C,map_pow,map_pow,evalAt_X,evalAt_X]
  exact h.piece_eval (ray_coeff hp _)

/-- All values of an integral element over any fixed fiber satisfy one
nonzero scalar polynomial. -/
theorem values_algebraic {S : Subalgebra K A[X]} {z : A[X]}
    (hi : IsIntegral S z) (p : A[X] →ₐ[K] K) :
    ∃ f : K[X], f ≠ 0 ∧ ∀ q : A[X] →ₐ[K] K, (∀ c ∈ S, p c = q c) → f.eval (q z) = 0 := by
  obtain ⟨f,hf,hz⟩ := hi
  let φ : S →+* K := (p.comp S.val).toRingHom
  refine ⟨f.map φ,(hf.map φ).ne_zero,fun q hq => ?_⟩
  have hh : (algebraMap K K).comp φ = q.toRingHom.comp (algebraMap S A[X]) := by
    apply RingHom.ext
    intro c
    exact hq c c.property
  change aeval z f = 0 at hz
  have he := map_aeval_eq_aeval_map hh f z
  rw [hz,map_zero] at he
  exact he.symm

variable [IsAlgClosed K]

/-- A nontrivial integral character is onto on geometric points, even
when it is a multiple of the characteristic. -/
theorem character_onto {j : ℕ} (ν : CharTwo.Lattice j) (hν : ν ≠ 0) (c : Kˣ) :
    ∃ t : TorusPoints K j, character ν t = c := by
  obtain ⟨i,hi⟩ : ∃ i, ν i ≠ 0 := by
    by_contra! h
    exact hν (funext h)
  have hn : 0 < (ν i).natAbs := Int.natAbs_pos.mpr hi
  rcases lt_or_gt_of_ne hi with h | h
  · obtain ⟨z,hz⟩ := roots_units c⁻¹ hn
    refine ⟨fun k => if i = k then z else 1,?_⟩
    rw [character_coord]
    rw [← zpow_natCast,Int.natCast_natAbs,abs_of_neg h,zpow_neg] at hz
    exact inv_injective hz
  obtain ⟨z,hz⟩ := roots_units c hn
  refine ⟨fun k => if i = k then z else 1,?_⟩
  rw [character_coord]
  rwa [← zpow_natCast,Int.natCast_natAbs,abs_of_pos h] at hz

theorem Rel.conjugate (h : Rel r (1 : G.Point K) v a b)
    (hr : r ∈ d.inducedSpace μ) (t : TorusPoints K F.rank) :
    Rel r (1 : G.Point K) (F.T.τ t * v * (F.T.τ t)⁻¹) a b := by
  intro g
  let k := F.T.τ t
  have hform (w : G.Point K) : G.regular (G.regularL g r) (k*w*k⁻¹) =
      F.T.χ μ k * G.regular (G.regularL (k⁻¹*g) r) w := by
    rw [(d.mem_inducedSpace.mp (d.inducedSpace_stable _ _ _ hr)).2.2 _ k ⟨t,rfl⟩,
      G.regular_left,G.regular_left,mul_inv_rev,inv_inv,mul_assoc]
    rfl
  have hh := congrArg (fun c => F.T.χ μ k * c) (h (k⁻¹*g))
  rw [← mul_assoc,← mul_assoc,← hform,← hform,mul_one,mul_inv_cancel] at hh
  exact hh

theorem eig_zero_off_top {ν : F.P} (hx : x ∈ d.inducedSpace μ)
    (he : x ∈ d.weights.eig G.regularL ν) (hn : ν ≠ μ) :
    G.regular x 1 = 0 := by
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) (sub_ne_zero.mpr (Ne.symm hn))
  have hc := d.inducedSpace_value hx he t 1
  rw [mul_one,mul_inv_cancel] at hc
  by_contra h
  apply ht
  rw [character_zero]
  exact Units.ext (mul_right_cancel₀ h (hc.symm.trans (one_mul _).symm))

theorem eig_top_minor (s : d.SectionData) (hr : F.Minor μ r)
    (hx : x ∈ d.inducedSpace μ) (he : x ∈ d.weights.eig G.regularL μ) :
    x = G.regular x 1 • r := by
  have ht : d.weights.Highest G.regularL μ x := by
    have hh := d.regular_split.proj_highest s.big.up
      (inducedSpace_level s.big (s.parameters.contracts s.positive) μ hx) (i := μ) rfl
    rwa [d.regular_split.proj_same he] at hh
  apply sub_eq_zero.mp
  apply s.big.opposite_dense
  intro u hu t ht' v hv
  have hs := d.mem_inducedSpace.mp hx
  have hm := d.mem_inducedSpace.mp (hr.induced (d := d) s.separates)
  rw [map_sub,Pi.sub_apply,map_smul,Pi.smul_apply,smul_eq_mul,hs.2.1 _ _ hv,hm.2.1 _ _ hv,
    hs.2.2 _ _ ht',hm.2.2 _ _ ht',SectionData.on_upper_minor hr _ (unipotents_inv hu),mul_one]
  have hu' := congrArg (fun z => G.regular z 1) (ht.2 u hu)
  rw [G.regular_left,mul_one] at hu'
  rw [hu',mul_comm,sub_self]

variable [CharP K 2] [Algebra.FiniteType K A]

theorem Rel.off_top (h : Rel r (1 : G.Point K) v a b)
    (red : G.Reductive) (hμ : d.Dominant μ) (hr : F.Minor μ r)
    (hx : x ∈ d.inducedSpace μ) {ν : F.P} (he : x ∈ d.weights.eig G.regularL ν)
    (hn : ν ≠ μ) : G.regular x v * b = 0 := by
  obtain ⟨f,hf,hval⟩ := values_algebraic (section_integral red hμ hr hx)
    (evalAt (1 : G.Point K) a)
  by_contra hne
  apply hf
  apply poly_units_ext
  intro c
  let z := Units.mk0 (G.regular x v * b) hne
  obtain ⟨t,ht⟩ := character_onto (μ - ν) (sub_ne_zero.mpr (Ne.symm hn)) (c*z⁻¹)
  have hc := h.conjugate (hr.induced (d := d) (G.separating_of_smooth red.smooth)) t
  have hroot := hval (evalAt _ b) (fun _ hp => hc.on_algebra hp)
  rw [map_mul,evalAt_C,evalAt_X,d.inducedSpace_value hx he,ht,mul_assoc] at hroot
  change f.eval (↑(c*z⁻¹) * (z : K)) = 0 at hroot
  rw [← Units.val_mul,inv_mul_cancel_right] at hroot
  rw [eval_zero]
  exact hroot

theorem Rel.at_one (h : Rel r (1 : G.Point K) v a b)
    (red : G.Reductive) (hμ : d.Dominant μ) (hr : F.Minor μ r)
    (hx : x ∈ d.inducedSpace μ) : G.regular x 1 * a = G.regular x v * b := by
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let s := rank.sectionData hd red
  have h0 : G.regular r 1 * a = G.regular r v * b := by
    have hh := h 1
    rwa [map_one,one_apply_eq_self] at hh
  rw [← d.regular_split.sum_proj x,map_sum,Finset.sum_apply,Finset.sum_apply,
    Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hi := d.regular_split.proj_mem (fun t _ => d.inducedSpace_stable _ t) hx i
  have he := d.regular_split.weight_proj i x
  by_cases hn : i = μ
  · subst i
    rw [eig_top_minor s hr hi he,map_smul,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_assoc,mul_assoc,h0]
  rw [eig_zero_off_top hi he hn,zero_mul,h.off_top red hμ hr hi he hn]

theorem section_constant (red : G.Reductive) (hμ : d.Dominant μ)
    (hr : F.Minor μ r) (hx : x ∈ d.inducedSpace μ) :
    Fiber.Constant (ray G r).algebra.val (C x * X) := by
  intro p q hpq
  let u : G.Point K := ⟨p.comp CAlgHom⟩
  let v : G.Point K := ⟨q.comp CAlgHom⟩
  have hh : Rel r u v (p X) (q X) := by
    intro g
    have hg := DFunLike.congr_fun hpq
      (⟨_,(ray G r).generator (piece_gen r g)⟩ : (ray G r).algebra)
    change p (C (G.regularL g r) * X) = q (C (G.regularL g r) * X) at hg
    rw [map_mul,map_mul] at hg
    exact hg
  have ht := hh.translate u⁻¹
  rw [inv_mul_cancel] at ht
  have hf := ht.at_one red hμ hr (d.inducedSpace_stable _ u⁻¹ _ hx)
  rw [G.regular_left,G.regular_left,inv_inv,mul_one,mul_inv_cancel_left] at hf
  rw [map_mul,map_mul]
  exact hf

/-- A homogeneous common denominator for one Frobenius power. -/
theorem rational_power (red : G.Reductive) (hμ : d.Dominant μ)
    (hr : F.Minor μ r) (hx : x ∈ d.inducedSpace μ) :
    ∃ (n m : ℕ) (z : A), z ≠ 0 ∧ z ∈ piece G r m ∧
      z * x^(2^n : ℕ) ∈ piece G r (m + 2^n) := by
  let := red.domain
  let : Algebra.FiniteType K A[X] := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A A[X])
  obtain ⟨n,f,g,hg,hfg⟩ := Fiber.descend (ray G r).algebra.val _ Subtype.val_injective
    (section_constant red hμ hr hx)
  obtain ⟨m,hm⟩ : ∃ m : ℕ, g.val.coeff m ≠ 0 := by
    by_contra! hn
    apply hg
    apply Subtype.ext
    change g.val = 0
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    exact (hn i).trans (coeff_zero _).symm
  refine ⟨n,m,g.val.coeff m,hm,ray_coeff g.property m,?_⟩
  change f.val = (C x * X)^(2^n : ℕ) * g.val at hfg
  have hi := ray_coeff f.property (m + 2^n)
  rwa [hfg,mul_comm,mul_pow,← map_pow,← mul_assoc,coeff_mul_X_pow,coeff_mul_C] at hi

end
end LeviCheck.Power
