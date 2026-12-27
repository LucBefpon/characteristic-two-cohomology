import ProjBridgeTopology

/-! Degree n fractions of homogeneous polynomials on the actual closed
locus. In particular degree zero recovers its local rings. -/
noncomputable section
namespace ProjBridge.Coordinates
open MvPolynomial Char2Atlas
open PhaseTwo.ManuscriptEmbedding.Atlas (Germ germ_iff stalk_exists)
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] {T : ι → Subalgebra K E}
    (p : Coordinates T)

/-- Homogeneous fractions of degree n whose denominator misses q. -/
def FractionAt (n : ℕ) (q : p.Model) (z : E) : Prop :=
  ∃ (m : ℕ) (f g : MvPolynomial ι K), f.IsHomogeneous (n + m) ∧ g.IsHomogeneous m ∧
    g ∉ q.val.val.asIdeal ∧ z = aeval p.x f / aeval p.x g

theorem denominator {q : p.Model} {m : ℕ} {g : MvPolynomial ι K}
    (hg : g.IsHomogeneous m) (hn : g ∉ q.val.val.asIdeal) : aeval p.x g ≠ 0 := by
  have hq : p.homogeneousIdeal ≤ q.val.val.asIdeal := q.property
  exact fun e => hn (hq ((p.equation_iff hg).mpr e))

theorem fraction_test (i : ι) {n m : ℕ} {f g : MvPolynomial ι K}
    (hf : f.IsHomogeneous (n+m)) (hg : g.IsHomogeneous m) (hne : aeval p.x g ≠ 0) (z : E) :
    z / p.x i ^ n * (p.chartMap i g : E) = (p.chartMap i f : E) ↔
      z = aeval p.x f / aeval p.x g := by
  rw [p.chart_homogeneous i hf,p.chart_homogeneous i hg,pow_add,
    div_eq_mul_inv,← inv_pow,mul_comm z,mul_mul_mul_comm,eq_div_iff hne]
  exact mul_right_inj' (mul_ne_zero (pow_ne_zero n (inv_ne_zero (p.nz i)))
    (pow_ne_zero m (inv_ne_zero (p.nz i))))

theorem lift_pair (i : ι) (n : ℕ) (a b : T i) :
    ∃ (m : ℕ) (f g : MvPolynomial ι K), f.IsHomogeneous (n+m) ∧ g.IsHomogeneous m ∧
      p.chartMap i f = a ∧ p.chartMap i g = b := by
  obtain ⟨d,f,hf,rfl⟩ := p.lift_homogeneous i a
  obtain ⟨e,g,hg,rfl⟩ := p.lift_homogeneous i b
  have hx (k : ℕ) : (X i ^ k : MvPolynomial ι K).IsHomogeneous k := by
    simpa only [one_mul] using (isHomogeneous_X K i).pow k
  refine ⟨d+e, X i ^ (n+e) * f, X i ^ d * g,?_,(hx d).mul hg,?_,?_⟩
  · rw [← Nat.add_assoc, Nat.add_right_comm]
    exact (hx (n+e)).mul hf
  · rw [map_mul,map_pow,p.chart_omitted,one_pow,one_mul]
  · rw [map_mul,map_pow,p.chart_omitted,one_pow,one_mul]

theorem fraction_chart (i : ι) (r : PrimeSpectrum (T i)) (n : ℕ) (z : E) :
    p.FractionAt n (p.fromChart i r) z ↔ Germ r.asIdeal (z / p.x i ^ n) := by
  constructor
  · rintro ⟨m,f,g,hf,hg,hn,he⟩
    exact ⟨p.chartMap i g,p.chartMap i f,mt (p.fromChart_mem i r hg).mpr hn,
      (p.fraction_test i hf hg (p.denominator hg hn) z).mpr he⟩
  · rintro ⟨b,a,hb,he⟩
    obtain ⟨m,f,g,hf,hg,rfl,rfl⟩ := p.lift_pair i n a b
    have hn := mt (p.fromChart_mem i r hg).mp hb
    exact ⟨m,f,g,hf,hg,hn,(p.fraction_test i hf hg (p.denominator hg hn) z).mp he⟩

variable [∀ i, IsFractionRing (T i) E]

theorem ring_exists (q : p.Model) : ∃ B : Subalgebra K E, ∀ z, z ∈ B ↔ p.FractionAt 0 q z := by
  obtain ⟨i,hi⟩ := q.val.property.2
  obtain ⟨r,rfl⟩ := (show q ∈ Set.range (p.fromChart i) by rw [p.chart_range]; exact hi)
  obtain ⟨B,I,h⟩ := stalk_exists (E := E) r.isPrime
  refine ⟨B, fun z => ?_⟩
  rw [p.fraction_chart,pow_zero,div_one,germ_iff h]

def modelRings (q : p.Model) : Subalgebra K E := (p.ring_exists q).choose

theorem model_mem (q : p.Model) (z : E) :
    z ∈ p.modelRings q ↔ p.FractionAt 0 q z := (p.ring_exists q).choose_spec z

def modelChart (i : ι) : Affine p.modelRings (T i) where
  pt := p.fromChart i
  emb := p.chart_embedding i
  localRing r z := by rw [p.model_mem,p.fraction_chart,pow_zero,div_one]

theorem model_cover (q : p.Model) : ∃ i, q ∈ (p.modelChart i).domain := by
  obtain ⟨i,hi⟩ := q.val.property.2
  exact ⟨i,show q ∈ Set.range (p.fromChart i) by rw [p.chart_range]; exact hi⟩

end ProjBridge.Coordinates
end
