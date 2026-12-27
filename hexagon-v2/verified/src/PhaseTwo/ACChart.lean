import PhaseTwo.ACPull

/-!
# A test by powers of linear functions

Suppose enough functions on the group restrict to odd powers of linear functions on
the integrated lines, up to a nonzero scalar. Given any involution, use functions which
also do not vanish at that involution. Then the linear terms are regular locally at
the involution, since squares are already regular. We obtain both directions of the
variety isomorphism.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

section General

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

def denominators (φ : B →ₐ[K] C) (c : C) : Ideal B where
  carrier := {d | φ d * c ∈ φ.range}
  zero_mem' := by
    change φ 0 * c ∈ φ.range
    rw [map_zero, zero_mul]
    exact φ.range.zero_mem
  add_mem' := by
    intro d f hd hf
    change φ (d+f) * c ∈ φ.range
    rw [map_add, add_mul]
    exact φ.range.add_mem hd hf
  smul_mem' := by
    intro a d hd
    change φ (a*d) * c ∈ φ.range
    rw [map_mul, mul_assoc]
    exact φ.range.mul_mem ⟨a,rfl⟩ hd

def localRange (φ : B →ₐ[K] C) (p : B →ₐ[K] K) : Subalgebra K C where
  carrier := {c | ∃ d : B, p d ≠ 0 ∧ φ d * c ∈ φ.range}
  algebraMap_mem' := by
    intro u
    refine ⟨1,by simp,?_⟩
    rw [map_one,one_mul]
    exact φ.range.algebraMap_mem _
  zero_mem' := ⟨1,by simp,by rw [mul_zero]; exact φ.range.zero_mem⟩
  one_mem' := ⟨1,by simp,by rw [mul_one]; exact ⟨_,rfl⟩⟩
  add_mem' := by
    rintro c f ⟨d,hd,he⟩ ⟨g,hg,hi⟩
    refine ⟨d*g,by rw [map_mul]; exact mul_ne_zero hd hg,?_⟩
    rw [map_mul,mul_add, mul_assoc (φ d) (φ g) f, mul_comm (φ d) (φ g), mul_assoc]
    exact φ.range.add_mem (φ.range.mul_mem ⟨_,rfl⟩ he) (φ.range.mul_mem ⟨_,rfl⟩ hi)
  mul_mem' := by
    rintro c f ⟨d,hd,he⟩ ⟨g,hg,hi⟩
    refine ⟨d*g,by rw [map_mul]; exact mul_ne_zero hd hg,?_⟩
    rw [map_mul,mul_mul_mul_comm]
    exact φ.range.mul_mem he hi

omit [CharP K 2] in
theorem mem_range_of_local [Algebra.FiniteType K B] (φ : B →ₐ[K] C)
    (c : C) (h : ∀ p : B →ₐ[K] K, c ∈ localRange φ p) : c ∈ φ.range := by
  have he : denominators φ c = ⊤ := by
    by_contra hn
    obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨p,hp⟩ := Vertex.maximal_character K M
    obtain ⟨d,hd,he⟩ := h p
    rw [← hp] at hsub
    exact hd (hsub he)
  have hm : φ 1 * c ∈ φ.range := (Ideal.eq_top_iff_one _).mp he
  rwa [map_one,one_mul] at hm

end General

/-- A matrix coefficient after rescaling at the identity. -/
def PowerTest (red : G.Reductive) (a : A) : Prop :=
  G.ε a ≠ 0 ∧ ∃ r : ℕ, ∀ (x : Null G) (t : K),
    (line red x t).eval a * G.ε a ^ (2*r) = (G.ε a + t * x.val.val.lin a) ^ (2*r+1)

theorem PowerTest.regular {red : G.Reductive} {a : A} (ha : PowerTest red a) :
    RegularCoefficients red a := by
  obtain ⟨hε,r,he⟩ := ha
  let p : G.Cone[X] :=
    (C (algebraMap K G.Cone (G.ε a)) + X * C (jet G a)) ^ (2*r+1) *
      C (algebraMap K G.Cone ((G.ε a ^ (2*r))⁻¹))
  have hp (x : Null G) :
      p.map (coneEval x.val x.property).toRingHom = path red x a := by
    apply Polynomial.funext
    intro t
    simp only [p, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      map_X, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
      Algebra.algebraMap_self_apply, eval_mul, eval_pow, eval_add, eval_X, eval_C,
      jet_eval, path_eval]
    rw [← he, mul_inv_cancel_right₀ (pow_ne_zero _ hε)]
  intro n
  refine (mem_coneFunctions _).mpr ⟨p.coeff n, fun x => ?_⟩
  rw [← hp, coeff_map]
  rfl

theorem PowerTest.local {red : G.Reductive} {φ : G.Involutions →ₐ[K] G.Cone}
    (hf : Pullback red φ) (p : G.Involutions →ₐ[K] K) {a : A} (ha : PowerTest red a)
    (hp : p (Inversion.restrict G.σ a) ≠ 0) : jet G a ∈ localRange φ p := by
  obtain ⟨hε,r,he⟩ := ha
  let u : G.Cone := algebraMap K G.Cone (G.ε a) + jet G a
  let b : G.Involutions := Inversion.restrict G.σ a
  have hpow : u^(2*r+1) = φ (b * algebraMap K G.Involutions (G.ε a ^ (2*r))) := by
    apply cone_ext
    intro x
    have hone : scale x 1 = x := Subtype.ext (one_smul K x.val)
    have hx := he x 1
    rw [line,hone,one_mul] at hx
    rw [map_pow, hf, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply,
      involutionEval_restrict]
    simp only [u,map_add,AlgHom.commutes,Algebra.algebraMap_self_apply,jet_eval,hx]
  have hu : u ∈ localRange φ p := by
    let d := (frobPsiRingHom red u)^r
    have hd : φ d = u^(2*r) := by dsimp only [d]; rw [map_pow,hf.square,pow_mul]
    have heq : d * frobPsiRingHom red u * d =
        (b * algebraMap K G.Involutions (G.ε a ^ (2*r)))^2 := by
      apply hf.injective
      rw [map_pow, ← hpow, map_mul, map_mul, hd, hf.square, ← pow_add, ← pow_add, ← pow_mul]
      congr 1
      omega
    refine ⟨d,?_,?_⟩
    · intro hz
      have h := congrArg p heq
      rw [map_mul, hz, mul_zero, map_pow, map_mul, AlgHom.commutes,
        Algebra.algebraMap_self_apply] at h
      exact (pow_ne_zero 2 (mul_ne_zero hp (pow_ne_zero _ hε))) h.symm
    · rw [hd, ← pow_succ, hpow]
      exact ⟨_,rfl⟩
  have h := (localRange φ p).sub_mem hu ((localRange φ p).algebraMap_mem (G.ε a))
  rwa [show u - algebraMap K G.Cone (G.ε a) = jet G a from add_sub_cancel_left _ _] at h

/-- Cotangent spanning by the tests allowed to be used in each chart. -/
def PowerSpanning (red : G.Reductive) : Prop :=
  ∀ y : G.Point K, y^2 = 1 → ∀ v : G.lie,
    (∀ a : A, PowerTest red a → y.eval a ≠ 0 → v.val.lin a = 0) → v = 0

theorem PowerSpanning.iso {red : G.Reductive} (h : PowerSpanning red) : ExpIsVarietyIso red := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨φ,hf⟩ := exists_pullback red (regularCoefficients_of_cotangent red
    (fun v hv => h 1 (one_pow 2) v fun a ha _ => hv a ha.regular))
  apply hf.iso
  intro c
  apply mem_range_of_local φ c
  intro p
  let y := G.involutionPoints p
  apply all_of_jet
  intro v hv
  refine h y.val y.property v fun a ha hn => hv a (ha.local hf p ?_)
  have he : involutionEval y.val y.property = p := (G.involutionPoints (R := K)).symm_apply_apply p
  rwa [← he, involutionEval_restrict]

end
end CharTwo.PhaseTwo.AC
