import EveCartierDense

/-!
# The explicit Cartier formula on the given source

The first theorem compares the released Borel trace at the inverse
orbit chart. The second evaluates the morphism from the public theorem
on every section of the original open. The last gives the normalized
ratio for the literal product and the morphism used inside that theorem.
-/
noncomputable section
namespace EveCartier
open TopologicalSpace Char2Atlas QuotAtlas TargetBridge FrobBridge FrobBridge.Space
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen CharTwo.AffineGroup.Flag
open PhaseTwo.ManuscriptEmbedding PhaseTwo.Trace PhaseTwo.ManuscriptVolume JointEight
open PhaseTwo.ManuscriptPicard (canonical)
open CanonicalOrbit.Commutator
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {B : G.Flag} {d : B.Data}

theorem dense_borel (red : G.Reductive) (q : d.RootGroups) (hn : q.n^2 = 1) :
    let j := G.σ.comp (tateRoot red hn)
    let w := multiplier red q
    let B₀ := borel q (j w)
    B₀ ≠ 0 ∧ (∃ c : K, c ≠ 0 ∧ B₀ = c • j (high red q (fullLabel red d))) ∧
      ∀ y, borel q (j (w*y)) = B₀ * j (denseOperator red d y)^2 := by
  intro j w B₀
  let := red.domain
  obtain ⟨C,v,z,f⟩ := frame_at red q hn
  obtain ⟨b,hb,h₁,h⟩ := normalize (red := red) f f.dual (multiplier_scalar (red := red) f q)
  obtain ⟨hz,ht⟩ := borel_formula (red := red) f
  have h₀ : B₀ = b^2 • borel q (j z) := by
    change borel q (j (multiplier red q)) = _
    rw [ht,h₁,AlgHom.commutes,← map_pow,Algebra.smul_def,mul_comm]
  refine ⟨h₀.trans_ne (smul_ne_zero (pow_ne_zero 2 hb) hz),?_,?_⟩
  · obtain ⟨u⟩ := (d.schemeTheoremB red).original.tate_weights.upper
    obtain ⟨ha,hh⟩ := high_spec red q (fullLabel red d)
    obtain ⟨a,ha',he⟩ := line_scalar u (fullLabel red d)
      (frame_highest (red := red) f) hh f.nonzero ha
    obtain ⟨c,hc,hv⟩ := f.trace
    refine ⟨b^2*(c*a),mul_ne_zero (pow_ne_zero 2 hb) (mul_ne_zero hc ha'),?_⟩
    rw [h₀,hv,he,map_smul,smul_smul,smul_smul,mul_assoc]
  intro y
  unfold w
  rw [ht,h,h₀,dense_eq (red := red) f,map_smul,smul_pow,smul_mul_assoc,mul_smul_comm]

variable (E : Type) [Field E] [CharP E 2] [Algebra K E] [Algebra (Untwist K G.T) E]
    [IsScalarTower K (Untwist K G.T) E] [IsFractionRing (Untwist K G.T) E]

/-- One nonzero output scalar works simultaneously on all coordinate
tuples, dual systems and local sections. No integral half is assumed. -/
theorem cartier_dense (red : G.Reductive) (q : d.RootGroups) (hn : q.n^2 = 1)
    (ω : canonical K (Fin d.D) (Untwist K G.T))
    (hω : Function.Bijective (fun a : Untwist K G.T => a • ω)) :
    let ι := algebraMap (Untwist K G.T) E
    let w := ι (multiplier red q)
    let U := zariski (charts (tateRoot red hn))
    let ψ := marked (denseSource red q hn)
    ∃ b : K, b ≠ 0 ∧ ∀ (x : Fin d.D → Untwist K G.T) a, dx K x = a • ω → a ≠ 0 →
      (∃ δ : Fin d.D → E →ₗ[squares E] E, Dual (ι ∘ x) δ) ∧
      ∀ δ : Fin d.D → E →ₗ[squares E] E, Dual (ι ∘ x) δ →
        top δ (w / ι a) = (algebraMap K E b / ι a)^2 ∧
        ∀ (W : Opens U) (s : (openSpec K U).obj W) (r : W),
          top δ (w * value K E W s r / ι a) =
            (algebraMap K E b * value K E W (sectionsOf ψ W s) r / ι a)^2 := by
  obtain ⟨C,v,z,f⟩ := frame_at red q hn
  rw [marked_frame (red := red) f q hn]
  exact cartier_multiple E (red := red) f q hn _ (multiplier_scalar (red := red) f q)
    (dense_targets red (frame_charts (red := red) f) q).choose_spec.2 ω hω

/-- The normalized literal product at the coordinated source.
The nonzero denominator is the top coefficient at 1. The quotient
gives the square of the actual output in the common function field. -/
theorem cartier_product (red : G.Reductive) (q : d.RootGroups) (hn : q.n^2 = 1)
    (i : d.Λ) (hi : i.val + i.val = d.rootSum)
    (ω : canonical K (Fin d.D) (Untwist K G.T))
    (hω : Function.Bijective (fun a : Untwist K G.T => a • ω))
    (x : Fin d.D → Untwist K G.T) (a : Untwist K G.T) (hx : dx K x = a • ω) (ha : a ≠ 0) :
    let ι := algebraMap (Untwist K G.T) E
    let w := ι (product red q i)
    let U := zariski (charts (tateRoot red hn))
    let ψ := marked (coordinatedSource red q hn)
    (∃ δ : Fin d.D → E →ₗ[squares E] E, Dual (ι ∘ x) δ) ∧
    ∀ δ : Fin d.D → E →ₗ[squares E] E, Dual (ι ∘ x) δ →
      top δ (w / ι a) ≠ 0 ∧
      ∀ (W : Opens U) (s : (openSpec K U).obj W) (r : W),
        top δ (w * value K E W s r / ι a) / top δ (w / ι a) =
          value K E W (sectionsOf ψ W s) r ^ 2 := by
  obtain ⟨b,hb,h⟩ := cartier_dense E red q hn ω hω
  rw [multiplier_product red q i hi,marked_choices red q hn] at h
  obtain ⟨hd,he⟩ := h x a hx ha
  refine ⟨hd,fun δ hδ => ?_⟩
  obtain ⟨h₁,hs⟩ := he δ hδ
  have h₀ := div_ne_zero ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hb)
    ((map_ne_zero_iff _ (IsFractionRing.injective (Untwist K G.T) E)).mpr ha)
  refine ⟨h₁.trans_ne (pow_ne_zero 2 h₀),fun W s r => ?_⟩
  rw [hs W s r,h₁,← div_mul_eq_mul_div,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 h₀)]

#print axioms dense_borel
#print axioms cartier_dense
#print axioms cartier_product
end EveCartier
end
