import LeviCheck.Descent
import LeviCheck.FiniteCriterion
import LeviCheck.Power
import LeviCheck.Position

/-!
# Good restriction of induced modules to geometric Levis

For each L-highest vector in the space of sections on G, multiplication
of translates lifts all products of translates of its L-minor. A power
of each L-section is in their span. The trace descends the leading term
to the original inducing weight, without dividing the character lattice.
-/
namespace LeviCheck
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.Highest

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {L : AffineGroup K A} {G : AffineGroup K B} {F : L.Flag} {d : F.Data}
  {J : G.Flag} {b : J.Data}

section
variable [Infinite K] {ι : L.Hom G} {μ : F.P} {lam : J.P} {v : B} {r : A}

theorem stable_induced (ι : L.Hom G) (b : J.Data) (lam : J.P) :
    Weights.Stable (G.leftRegular.alongHom ι).rep.onPoints (b.inducedSpace lam) := by
  intro g x hx
  rw [along_left]
  exact b.inducedSpace_stable _ _ _ hx

theorem weight_pow {X : L.AlgebraAction B} (hv : v ∈ d.weight X.rep μ) (n : ℕ) :
    v^n ∈ d.weight X.rep (n • μ) := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero]
    exact d.weight_one X
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact d.weight_mul X ih hv

/-- Simultaneous control of the two weights under multiplication. -/
theorem lift_product (hv : v ∈ b.inducedSpace lam)
    (hlead : Leading d (G.leftRegular.alongHom ι).rep μ v r v)
    {I : Type} (s : Finset I) (g : I → L.Point K) :
    ∃ x ∈ b.inducedSpace (s.card • lam),
      Leading d (G.leftRegular.alongHom ι).rep (s.card • μ) (v^s.card)
        (∏ i ∈ s, L.regularL (g i) r) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, zero_smul, zero_smul, pow_zero, Finset.prod_empty]
    exact ⟨1, inducedSpace_one, Leading.one _ _⟩
  | insert i s hi ih =>
    obtain ⟨x, hx, hh⟩ := ih
    rw [Finset.card_insert_of_notMem hi, succ_nsmul, succ_nsmul, pow_succ,
      Finset.prod_insert hi, mul_comm (L.regularL (g i) r)]
    exact ⟨_, inducedSpace_mul hx (stable_induced ι b lam (g i) _ hv),
      hh.mul (hlead.translate (g i))⟩

/-- Linear combinations preserve the specified coefficient, including
every vanishing coefficient outside the prescribed weight. -/
theorem lift_span (hv : v ∈ b.inducedSpace lam)
    (hlead : Leading d (G.leftRegular.alongHom ι).rep μ v r v)
    {n : ℕ} {y : A} (hy : y ∈ Power.piece L r n) :
    ∃ x ∈ b.inducedSpace (n • lam),
      Leading d (G.leftRegular.alongHom ι).rep (n • μ) (v^n) y x := by
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, rfl⟩ := h
    simpa only [Finset.card_univ, Fintype.card_fin] using lift_product hv hlead Finset.univ g
  | zero =>
    exact ⟨0, Submodule.zero_mem _, Leading.zero (weight_pow hlead.weight n)⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨x, hx, h⟩ := ha
    obtain ⟨y, hy, k⟩ := hb
    exact ⟨x+y, Submodule.add_mem _ hx hy, h.add k⟩
  | smul c _ _ ha =>
    obtain ⟨x, hx, h⟩ := ha
    exact ⟨c • x, Submodule.smul_mem _ c hx, h.smul c⟩

variable [CharP K 2] [Nontrivial B] {p : d.RootGroups}

/-- Descend any finite number of times in the given section spaces.
The vector at each step lives in the original coordinate algebra. -/
theorem descend_power (sep : G.separating) (gen : Generates p) (T : B →ₗ[K] B)
    (ht : ∀ i : J.P,
      CanonicalTrace (G.leftRegular.alongHom ι) p (b.inducedSpace (i+i)) T ∧
      ∀ x ∈ b.inducedSpace (i+i), ∃ y ∈ b.inducedSpace i, y^2 = T x)
    (hw : v ∈ d.weight (G.leftRegular.alongHom ι).rep μ)
    (n : ℕ) (h : ∃ x ∈ b.inducedSpace ((2^n : ℕ) • lam),
      Leading d (G.leftRegular.alongHom ι).rep ((2^n : ℕ) • μ) (v^(2^n : ℕ))
        (r^(2^n : ℕ)) x) :
    ∃ x ∈ b.inducedSpace lam, Leading d (G.leftRegular.alongHom ι).rep μ v r x := by
  induction n with
  | zero => simpa only [pow_zero, one_smul, pow_one] using h
  | succ n ih =>
    apply ih
    rw [pow_succ, Nat.mul_comm (2^n) 2, mul_smul, mul_smul, two_smul, two_smul,
      Nat.mul_comm 2 (2^n), pow_mul, pow_mul] at h
    obtain ⟨x, hx, lead⟩ := h
    obtain ⟨c, root⟩ := ht ((2^n : ℕ) • lam)
    obtain ⟨y, hy, he⟩ := root x hx
    exact ⟨y, hy, c.descend gen sep (weight_pow hw _) hx he lead⟩

end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

/-- Fullness for any line bundle with the given ambient flag, as soon as
the two simple root systems are placed compatibly. -/
theorem full_induced (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (d : F.Data) (b : J.Data)
    (place : ∀ (p : d.RootGroups) (r : b.RootGroups), RootPlacement ι p r)
    (lam : J.P) :
    Full d (G.leftRegular.alongHom ι).rep (b.inducedSpace lam) := by
  let := redG.domain
  let q := d.orderSectionData redL
  obtain ⟨rank, hr⟩ := root_structure K G redG J b
  let qG := rank.sectionData hr redG
  obtain ⟨T, ht⟩ := trace_for_placement redG ι q.parameters qG (rank.spaces hr) rank.central
    hr (place q.parameters qG.parameters)
  have gen : Generates q.parameters := Position.simple_generate redL d q.parameters
  intro μ v hv hv0 hh y hy
  have hμ := q.parameters.dominant (Flag.rational_coefficients _) hh hv0
  have minor := principalMinor_spec redL F d μ hμ
  have lead := Leading.of_highest q.big (q.parameters.contracts q.positive) hh minor
  obtain ⟨n, hn⟩ := Power.section_power redL d hμ y hy
  exact descend_power qG.separates gen T ht hh.1 n (lift_span hv lead hn)

/-- A good filtration of every induced module in a compatible chamber.
Even the inducing weight is arbitrary. -/
theorem chain_induced (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (d : F.Data) (b : J.Data)
    (place : ∀ (p : d.RootGroups) (r : b.RootGroups), RootPlacement ι p r)
    (lam : J.P) :
    CharTwo.Chain (d.GoodStep (G.leftRegular.alongHom ι)) ⊥ (b.inducedSpace lam) := by
  let q := d.orderSectionData redL
  let r := b.orderSectionData redG
  have : Module.Finite K (b.inducedSpace lam) :=
    inducedSpace_finite r.big (r.parameters.contracts r.positive) r.representative
      (r.opposes.reverses r.representative) lam
  exact (full_induced redL redG ι d b place lam).chain q.parameters
    (q.parameters.contracts q.positive) (stable_induced ι b lam)

/-- All inducing characters at once for a single choice of ambient flag. -/
theorem levi_induced_chains (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) (d : F.Data) :
    ∃ (J : G.Flag) (b : J.Data), ∀ lam : J.P,
      CharTwo.Chain (d.GoodStep (G.leftRegular.alongHom ι)) ⊥ (b.inducedSpace lam) := by
  obtain ⟨J, b, _, he, hs⟩ := Position.exists_standard redL redG ι hι d
  exact ⟨J, b, chain_induced redL redG ι d b fun p r =>
    ⟨fun t => ⟨_, (he t).symm⟩, hs p r⟩⟩

end
end LeviCheck
