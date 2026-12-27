import PhaseTwo.OrbitModel

/-!
# The orbit image and the restriction theorem

The only lower bound that has to be carried from one representative
to another is the occurrence of every square of a reduced-stabilizer
invariant in the pullback from ambient infinitesimal invariants.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {y : B →ₐ[K] K} {Y : G.AlgebraAction C} {z : C →ₐ[K] K}
    {π : B →ₐ[K] C}

/-- A lower bound in the original ring of functions on the group. -/
def Full (X : G.AlgebraAction B) (y : B →ₐ[K] K) : Prop :=
  ∀ a ∈ G.rightInvariants (X.stabilizer y), ∃ b ∈ X.firstInvariants, X.orbitAt y b = a^2

theorem translate_pull (sep : G.separating) (X : G.AlgebraAction B)
    (y : B →ₐ[K] K) (g : G.Point K) (b : B) :
    X.orbitAt (y.comp (X.act g⁻¹)) b = G.rightPull g (X.orbitAt y b) := by
  apply sep
  intro l
  have h : l.eval (G.rightPull g (X.orbitAt y b)) = (l*g).eval (X.orbitAt y b) :=
    G.regular_right _ g l
  rw [h,orbitAt_eval,orbitAt_eval,mul_inv_rev,act_mul]
  rfl

theorem translate_conj (X : G.AlgebraAction B) (y : B →ₐ[K] K) (g l : G.Point K)
    (h : l ∈ X.stabilizer (y.comp (X.act g⁻¹))) : g⁻¹*l*g ∈ X.stabilizer y := by
  rw [mem_stabilizer] at h ⊢
  rw [act_mul,act_mul,← AlgHom.comp_assoc,← AlgHom.comp_assoc,h,
    AlgHom.comp_assoc,← act_mul,inv_mul_cancel,act_one]
  rfl

theorem Full.of_translate (sep : G.separating) {g : G.Point K}
    (ht : Full X (y.comp (X.act g⁻¹))) : Full X y := by
  intro a ha
  have h : G.rightPull g a ∈ G.rightInvariants (X.stabilizer (y.comp (X.act g⁻¹))) := by
    intro l hl
    have hi := ha _ (translate_conj X y g l hl)
    change G.rightPull l (G.rightPull g a) = _
    have e := congrArg (G.rightPull g) hi
    change G.rightPull g (G.rightPull (g⁻¹*l*g) a) = _ at e
    rw [← AlgHom.comp_apply,← rightPull_mul,← mul_assoc,mul_inv_cancel_left] at e
    rw [← AlgHom.comp_apply,← rightPull_mul,e]
  obtain ⟨b,hb,he⟩ := ht _ h
  rw [translate_pull sep,← map_pow] at he
  refine ⟨b,hb,?_⟩
  have e := congrArg (G.rightPull g⁻¹) he
  have hc (x : A) : G.rightPull g⁻¹ (G.rightPull g x) = x := by
    rw [← AlgHom.comp_apply,← rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply]
  exact (hc _).symm.trans (e.trans (hc _))

/-- The full chain of inclusions, with the actual pullback of Lie invariants. -/
structure Chain (Y : G.AlgebraAction C) (z : C →ₐ[K] K) : Prop where
  injective : Function.Injective (Y.orbitAt z)
  stabilizer_reduction : (Y.schemeStabilizer z).ideal.radical = Hull.ideal (Y.stabilizer z)
  invariants : ∀ a, a ∈ G.rightInvariants (Y.stabilizer z) ↔
    (Hull.incl (Y.stabilizer z)).RightFixed a
  squares : squareSet (Y.orbitAt z).range ⊆
    ((Y.orbitAt z).comp Y.lieInvariants.val).range
  equality : ↑((Y.orbitAt z).comp Y.lieInvariants.val).range =
    squareSet (G.rightInvariants (Y.stabilizer z))
  restriction : ((Y.orbitAt z).comp Y.lieInvariants.val).range ≤ (Y.orbitAt z).range
  invariant : (Y.orbitAt z).range ≤ G.rightInvariants (Y.stabilizer z)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Model.bounds (m : Model X y Y z π) (s : G.Smooth) (h : Full X y) :
    Y.OrbitBounds z (AlgHom.id K Y.firstInvariants) := by
  refine ⟨fun _ _ he => Subtype.ext (m.inj he),?_⟩
  intro a ha
  rw [m.stabilizer] at ha
  obtain ⟨b,hb,he⟩ := h _ ha
  exact ⟨⟨π b,Equivariant.on_first m.equiv hb⟩,
    (compare_pull (G.separating_of_smooth s) m.equiv m.base b).trans he⟩

theorem Model.chain (m : Model X y Y z π) (s : G.Smooth) (h : Full X y) :
    Chain Y z := by
  have b := m.bounds s h
  refine ⟨m.inj,Y.stabilizer_radical z,Y.mem_orbit_invariants z (G.separating_of_smooth s),
    ?_,?_,?_,?_⟩
  · rw [← Y.first_eq_lie]
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    refine ⟨⟨a^2,Y.squares_le (sq_mem K a)⟩,?_⟩
    exact map_pow (Y.orbitAt z) a 2
  · rw [← Y.first_eq_lie]
    apply Set.ext
    intro a
    constructor
    · rintro ⟨a,rfl⟩
      exact Y.orbitAt_root z s a.property
    rintro ⟨a,ha,rfl⟩
    exact b.lower a ha
  · rintro _ ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
  rintro _ ⟨a,rfl⟩
  exact Y.orbitAt_invariant z a

theorem Model.lifts (m : Model X y Y z π) (s : G.Smooth) (h : Full X y) :
    ∀ a ∈ Y.firstInvariants, ∃ b ∈ X.firstInvariants, π b = a := by
  intro a ha
  obtain ⟨f,hf,he⟩ := Y.orbitAt_root z s ha
  rw [m.stabilizer] at hf
  obtain ⟨b,hb,he'⟩ := h f hf
  refine ⟨b,hb,m.inj ?_⟩
  rw [compare_pull (G.separating_of_smooth s) m.equiv m.base,he',he]

theorem Model.lie_restriction (m : Model X y Y z π) (s : G.Smooth) (h : Full X y) :
    X.lieInvariants.map π = Y.lieInvariants := by
  rw [← X.first_eq_lie,← Y.first_eq_lie]
  exact le_antisymm (by rintro _ ⟨a,ha,rfl⟩; exact Equivariant.on_first m.equiv ha) (m.lifts s h)

theorem Model.full_of_row (m : Model X y Y z π) (s : G.Smooth)
    (hs : ∀ a ∈ Y.firstInvariants, ∃ b ∈ X.firstInvariants, π b = a)
    {F : G.Flag} {D : ℕ} (r : Y.OrbitRow z (AlgHom.id K Y.firstInvariants) F D) :
    Full X y := by
  intro f hf
  rw [← m.stabilizer] at hf
  have hl : f^2 ∈ (Y.pullOrbit z (AlgHom.id K Y.firstInvariants)).range := by
    change f^2 ∈ ((Y.pullOrbit z (AlgHom.id K Y.firstInvariants)).range : Set A)
    rw [r.image]
    exact ⟨f,hf,rfl⟩
  obtain ⟨a,ha⟩ := (AlgHom.mem_range _).mp hl
  obtain ⟨b,hb,he⟩ := hs a.val a.property
  refine ⟨b,hb,?_⟩
  rw [← compare_pull (G.separating_of_smooth s) m.equiv m.base,he]
  exact ha

end
end PhaseTwo.Orbit
