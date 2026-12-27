import PhaseTwo.COrderRestriction

/-!
# Grading of the induced symbol isomorphism on every paired closure

The target degree is polynomial degree in the ambient Lie algebra,
restricted to the closure and intersected with the invariant subring.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {red : G.Reductive} {x y z : Null G}

open CharTwo.Extension2C.PoincareOrbits

def polynomial (red : G.Reductive) (x : Null G) (q : ℕ) : Submodule K (lieRing red x) :=
  ((G.coneDegree q).map (quotient x.property).toLinearMap).comap (lieRing red x).val.toLinearMap

theorem polynomial_iff (red : G.Reductive) (x : Null G) (q : ℕ) (z : lieRing red x) :
    z ∈ polynomial red x q ↔ firstPart (lieAct red x) (quotient x.property) q z := by
  change (∃ a ∈ G.coneDegree q, quotient x.property a = z.val) ↔
    ∃ a, conePart G (q : ℤ) a ∧ quotient x.property a = z.val
  simp only [conePart,Int.natCast_nonneg,ite_true,Int.toNat_natCast]

theorem polynomial_lift (red : G.Reductive) (x : Null G) (q : ℕ) (z : lieRing red x) :
    z ∈ polynomial red x q ↔ ∃ a ∈ G.FirstExtq q, fromExt red x a = z := by
  have h : (G.coneAction red.smooth).Equivariant (lieAct red x) (quotient x.property) := (cone_model red.smooth x.property).equiv
  let M := firstGrading red h (quotient_surjective x.property)
    (closure_homogeneous x.property (Rep.scalable red x.property)) (lieU_surj red x)
  rw [polynomial_iff]
  constructor
  · intro hz
    obtain ⟨a,rfl⟩ := cupL_surj red x z
    have hp := proj_map G.internalGrading (cupL red x) M (restrictCup_pure h red) (q : ℤ) a
    refine ⟨G.barExt (G.internalGrading.proj q a),?_,?_⟩
    · rw [G.barExt_mem_iff,← G.cupDegree_nat]
      exact G.internalGrading.homogeneous q _
    rw [fromExt_bar,← hp]
    exact M.fixed hz
  rintro ⟨a,ha,rfl⟩
  obtain ⟨v,rfl⟩ := G.barExt.surjective a
  rw [fromExt_bar]
  apply restrictCup_pure h red
  rwa [cupDegree_nat,← G.barExt_mem_iff]

theorem fromGr_strict (red : G.Reductive) (x : Null G) (q : ℕ)
    (z : Gr (orderAtOne red x)) :
    z ∈ grade K (orderAtOne red x) q ↔
      ∃ a ∈ grade K G.F q, fromGr red x a = z := by
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := (mem_grade K _).mp h
    obtain ⟨a,ha,rfl⟩ := (order_is_image red x q _).mp hb
    exact ⟨_,(mem_grade K _).mpr ⟨a,ha,rfl⟩,fromGr_term red x ha⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨b,hb,rfl⟩ := (mem_grade K _).mp ha
  rw [fromGr_term]
  exact (mem_grade K _).mpr ⟨_,_,rfl⟩

theorem actualSymbols_degree (red : G.Reductive) (x : Null G) (q : ℕ)
    (z : Gr (orderAtOne red x)) :
    actualSymbols red x z ∈ polynomial red x q ↔ z ∈ grade K (orderAtOne red x) q := by
  rw [polynomial_lift,fromGr_strict]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨b,rfl⟩ := red.extSymbol.surjective a
    exact ⟨b,(red.extSymbol_degree q b).mp ha,(actualSymbols red x).injective
      ((fromGr_square red x b).trans he)⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,(red.extSymbol_degree q a).mpr ha,(fromGr_square red x a).symm⟩

theorem RestrictedSplitting.term {e : lieRing red x ≃ₐ[K] groupRing red x}
    (he : RestrictedSplitting red x e) (q : ℕ) (b : lieRing red x) (hb : b ∈ polynomial red x q) :
    ∃ h : e b ∈ orderAtOne red x q,
      actualSymbols red x (Symbol.term (orderAtOne red x) q (e b) h) = b := by
  obtain ⟨a,ha,rfl⟩ := (polynomial_lift red x q b).mp hb
  obtain ⟨v,rfl⟩ := G.barExt.surjective a
  rw [fromExt_bar]
  exact he.leading q v ((G.barExt_mem_iff q _).mp ha)

end
end PhaseTwo.Orbit
