import PhaseTwo.CCommon
import PhaseTwo.ManuscriptOrbitFaces
import PhaseTwo.OrbitTangent

/-!
# Proposition 8.2, lifting infinitesimal invariants on a reduced union

Take an arbitrary function on the ambient variety lifting the invariant.
Its square is invariant. Apply the one simultaneous Frobenius splitting
to this square. On each orbit closure in the subset the function agrees
with an invariant by Theorem C. Compatibility of the splitting with the
restriction ideal then gives the desired value on that closure. The
intersection of the orbit ideals is the given radical ideal.
-/
namespace PhaseTwo.ManuscriptUnion
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.ManuscriptOrbit
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {S : ↥X.lieInvariants →+ ↥X.lieInvariants} {f : B →ₐ[K] C}

theorem component [IsReduced C] (hS : RestrictionSplitting X S) (he : X.Equivariant Y f)
    (hr : X.lieInvariants.map f = Y.lieInvariants) {a : B}
    (ha : ∀ v : G.lie, f (X.deriv v a) = 0)
    (b : X.lieInvariants) (hb : b.val = a^2) :
    f (S b).val = f a := by
  have h : f a ∈ Y.lieInvariants := fun v => (Equivariant.on_deriv he v a).trans (ha v)
  rw [← hr,Subalgebra.mem_map] at h
  obtain ⟨c,hc,hc'⟩ := h
  let u : X.lieInvariants := ⟨c,hc⟩
  have hz : f (b-u^2).val = 0 := by
    change f (b.val - c^2) = 0
    rw [hb,map_sub,map_pow,map_pow,hc',sub_self]
  have h₁ : S (u^2) = u := by simpa only [mul_one,hS.one] using hS.linear u 1
  have h₂ := hS.kernel he _ hz
  rw [map_sub,h₁] at h₂
  change f ((S b).val - c) = 0 at h₂
  rw [map_sub,hc',sub_eq_zero] at h₂
  exact h₂

theorem quotient_action (X : G.AlgebraAction B) (sep : G.separating)
    {I : Ideal B} (hi : ∀ g : G.Point K, ∀ a ∈ I, X.act g a ∈ I) :
    ∃ Y : G.AlgebraAction (B ⧸ I), X.Equivariant Y (Ideal.Quotient.mkₐ K I) := by
  let M := LinearMap.ker (Ideal.Quotient.mkₐ K I).toLinearMap
  have hm (g : G.Point K) (a : B) (ha : a ∈ M) : X.rep.onPoints g a ∈ M := by
    rw [X.act_rep]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hi g a (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  apply X.exists_of_surjective _ (Ideal.Quotient.mkₐ_surjective _ _)
  intro u a ha
  exact Representation.stable_of_points sep X.rep M hm ha u

variable [CharP K 2] [Algebra.FiniteType K A]

def Lifts (X : G.AlgebraAction B) (S : ↥X.lieInvariants →+ ↥X.lieInvariants)
    (I : Ideal B) : Prop :=
  ∀ a : B, (∀ v : G.lie, X.deriv v a ∈ I) →
    ∀ b : X.lieInvariants, b.val = a^2 → (S b).val - a ∈ I

theorem lifts_image {I : Ideal B} {Z : G.AlgebraAction (B ⧸ I)} (h : Lifts X S I)
    (he : X.Equivariant Z (Ideal.Quotient.mkₐ K I)) :
    X.lieInvariants.map (Ideal.Quotient.mkₐ K I) = Z.lieInvariants := by
  let q := Ideal.Quotient.mkₐ K I
  apply le_antisymm
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := Subalgebra.mem_map.mp hy
    exact fun v => (Equivariant.on_deriv he v a).trans (by rw [ha v,map_zero])
  intro y hy
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I y
  have ha (v : G.lie) : X.deriv v a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
    ((Equivariant.on_deriv he v a).symm.trans (hy v))
  have hb : a^2 ∈ X.lieInvariants := by
    rw [← X.first_eq_lie]
    exact X.squares_le (Algebra.subset_adjoin ⟨a,rfl⟩)
  let b : X.lieInvariants := ⟨a^2,hb⟩
  have hz : q ((S b).val - a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h a ha b rfl)
  exact Subalgebra.mem_map.mpr ⟨_,(S b).property,sub_eq_zero.mp ((map_sub q _ _).symm.trans hz)⟩

variable [IsAlgClosed K]

theorem cone_lifts (red : G.Reductive) {I : Ideal G.Cone} (hr : I.IsRadical)
    (hi : ∀ g : G.Point K, ∀ a ∈ I, (G.coneAction red.smooth).act g a ∈ I)
    {S} (hS : RestrictionSplitting (G.coneAction red.smooth) S) :
    Lifts (G.coneAction red.smooth) S I := by
  intro a ha b hb
  rw [cone_inter red hr hi]
  simp only [Submodule.mem_iInf]
  intro x hx
  let := coord_domain red x
  apply (quotient_zero x.property _).mp
  rw [map_sub,sub_eq_zero]
  exact component hS (closure_equivariant red.smooth x.property)
    (restriction_and_images red x).1 (fun v => (quotient_zero x.property _).mpr (hx (ha v))) b hb

theorem group_lifts (red : G.Reductive) {I : Ideal G.Involutions} (hr : I.IsRadical)
    (hi : ∀ g : G.Point K, ∀ a ∈ I, (G.involutionAction red.smooth).act g a ∈ I)
    {T} (hT : RestrictionSplitting (G.involutionAction red.smooth) T) :
    Lifts (G.involutionAction red.smooth) T I := by
  intro a ha b hb
  rw [group_inter red hr hi]
  simp only [Submodule.mem_iInf]
  intro x hx
  let := group_domain red x
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change groupRes red x ((T b).val - a) = 0
  rw [map_sub,sub_eq_zero]
  exact component hT (group_model red x).equiv (restriction_and_images red x).2.1
    (fun v => Ideal.Quotient.eq_zero_iff_mem.mpr (hx (ha v))) b hb

def Onto (X : G.AlgebraAction B) : Prop :=
  ∀ I : Ideal B, I.IsRadical → (∀ g : G.Point K, ∀ a ∈ I, X.act g a ∈ I) →
    (∃ Y : G.AlgebraAction (B ⧸ I), X.Equivariant Y (Ideal.Quotient.mkₐ K I)) ∧
    ∀ Y : G.AlgebraAction (B ⧸ I), X.Equivariant Y (Ideal.Quotient.mkₐ K I) →
      X.lieInvariants.map (Ideal.Quotient.mkₐ K I) = Y.lieInvariants

theorem restriction (red : G.Reductive) :
    Onto (G.coneAction red.smooth) ∧ Onto (G.involutionAction red.smooth) := by
  obtain ⟨S,T,hs,ht,_⟩ := theoremC_splitting red
  have sep := G.separating_of_smooth red.smooth
  exact ⟨fun _ hr hi => ⟨quotient_action _ sep hi,fun _ => lifts_image (cone_lifts red hr hi hs)⟩,
    fun _ hr hi => ⟨quotient_action _ sep hi,fun _ => lifts_image (group_lifts red hr hi ht)⟩⟩

end
end PhaseTwo.ManuscriptUnion
