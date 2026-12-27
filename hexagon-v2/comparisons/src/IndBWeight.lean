import IndBFactors
import CharTwo.HighestCoefficients
import CharTwo.SymbolBiOrderHighest

/-!
Sign and label tests, without restricting the weights to the self-dual
monoid. A normalized section witnesses both the left character at the
identity and the inverse right character. Distinct labels cannot be
identified by an equivariant linear equivalence when the source is dominant.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A R : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (red : G.Reductive)
  [CommRing R] [Algebra K R] (a : F.P)
local notation "sep" => G.separating_of_smooth red.smooth

def torusLift (t : Fin F.rank → Rˣ) : (Hull.scheme F.minus).Point R :=
  (Torus.torusInto (d.halves red).2).point ((F.T.chartEquiv R).symm t)

def torusPoint (t : Fin F.rank → Rˣ) : G.Point R :=
  (Hull.incl F.minus).point (torusLift d red t)

theorem left_character (t : Fin F.rank → Rˣ) (s : Sections d red a R) :
    (H0.translate (torusPoint d red t) s).value (AlgHom.id K R) 1 =
      (↑(∏ i, t i ^ a i) : R) * s.value (AlgHom.id K R) 1 := by
  rw [H0.translate_value,mul_one]
  have h := s.change (AlgHom.id K R) 1 (torusLift d red t)
  rw [one_mul,torusLift,d.lowerCharacter_torus] at h
  exact h

theorem right_character (t : Fin F.rank → Rˣ) (s : Sections d red a R) :
    s.value (AlgHom.id K R) (torusPoint d red t) =
      (↑((∏ i, t i ^ a i)⁻¹) : R) * s.value (AlgHom.id K R) 1 := by
  have h := s.right (AlgHom.id K R) 1 (torusLift d red t)
  rw [one_mul,torusLift,d.lowerCharacter_torus] at h
  exact h

/-- Existence is imported for every dominant character, including
non-self-dual ones. The witness is built from an actual principal minor. -/
def normalized (ha : d.Dominant a) : NormalSection d.weights a where
  f := ⟨G.regular (Highest.principalMinor red F d a ha),
    d.mem_inducedSpace.mp ((Highest.principalMinor_spec red F d a ha).induced sep)⟩
  norm := (G.regular_one _).trans (Highest.principalMinor_spec red F d a ha).norm
  fixed u hu := by
    apply Subtype.ext
    funext g
    exact (G.regular_left _ u g).symm.trans
      (congrFun (congrArg G.regular ((Highest.principalMinor_spec red F d a ha).upper u hu)) g)

def highestSection (ha : d.Dominant a) : Sections d red a K :=
  ground d red a (normalized d red a ha).f

theorem normalized_value (ha : d.Dominant a) :
    (highestSection d red a ha).value (AlgHom.id K K) 1 = 1 :=
  (ground_point d red a _ 1).trans (normalized d red a ha).norm

theorem normalized_over (ha : d.Dominant a) (R : Type) [CommRing R] [Algebra K R] :
    ((highestSection d red a ha).restrict (Algebra.ofId K R)).value (AlgHom.id K R) 1 = 1 := by
  have h := (highestSection d red a ha).natural (AlgHom.id K K) (Algebra.ofId K R) 1
  rw [normalized_value,map_one,map_one] at h
  exact h.symm

/-- A concrete obstruction to exchanging the right rule and the left
evaluation character. Negation acts in the integral weight lattice. -/
theorem signs_differ (ha : d.Dominant a) (hn : a ≠ 0) :
    ∃ (s : Sections d red a K) (t : Fin F.rank → Kˣ),
      s.value (AlgHom.id K K) 1 = 1 ∧
      (H0.translate (torusPoint d red t) s).value (AlgHom.id K K) 1 ≠
        s.value (AlgHom.id K K) (torusPoint d red t) := by
  have hne : a ≠ -a := by
    intro e
    apply hn
    funext i
    have h : a i = -a i := congrFun e i
    change a i = 0
    omega
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  refine ⟨highestSection d red a ha,t,normalized_value d red a ha,?_⟩
  rw [left_character,right_character,normalized_value,mul_one,mul_one]
  rw [Lattice.character_neg] at ht
  exact fun e => ht (Units.ext e)

theorem ground_translate (g : G.Point K) (x : d.nabla a) :
    ground d red a (inducedAct d.weights a g x) = H0.translate g (ground d red a x) := by
  have h := ground_action d red a g x
  rw [Flag.Data.costandard,Induced.onPoints] at h
  exact h

/-- In particular even a proposed relabelling by -w₀ outside Λ is
detected. No dominance assumption on the proposed target is needed. -/
theorem label_rigid (ha : d.Dominant a) (b : F.P)
    (e : Sections d red a K ≃ₗ[K] Sections d red b K)
    (he : ∀ (u : G.Point K) (s : Sections d red a K),
      e (H0.translate u s) = H0.translate u (e s)) : a = b := by
  let q := (ground d red a).trans (e.trans (ground d red b).symm)
  have hq (u : G.Point K) (x : d.nabla a) :
      inducedAct d.weights b u (q x) = q (inducedAct d.weights a u x) := by
    apply (ground d red b).injective
    rw [ground_translate]
    unfold q
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,ground_translate,he]
  let p := d.orderSectionData red
  let c := normalized d red a ha
  have hh := c.highest p.big.oppositeCell p.big.normalizes
  apply p.induced_highest (f := q c.f) _ (q.map_ne_zero_iff.mpr c.nonzero)
  constructor
  · apply (d.weights.mem_eig _).mpr
    intro t ht
    rw [hq,(d.weights.mem_eig _).mp hh.1 t ht,map_smul]
  intro u hu
  rw [hq,hh.2 u hu]

#print axioms left_character
#print axioms right_character
#print axioms normalized_over
#print axioms signs_differ
#print axioms label_rigid
end IndB.Borel
