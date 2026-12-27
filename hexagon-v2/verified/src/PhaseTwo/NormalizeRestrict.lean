import PhaseTwo.NormalizeSpecialize

/-!
# Lifting all normal tests to the normalization of the involution locus

The hypothesis that the longest element negates every root holds in
the moving Levi. The intermediate step is a restriction morphism between
the actual normalizations, proved before taking any test point.
-/
namespace PhaseTwo.Normalize
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B S R : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] {i : B →ₐ[K] S}

open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.Rep
variable [IsAlgClosed K] [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P}

open Polynomial
open _root_.PhaseTwo.DefectGood
open scoped TensorProduct

omit [IsAlgClosed K] in
theorem invariant_square {X : G.AlgebraAction B} {Y : G.AlgebraAction S}
    (h : Normalizes X Y i) {s : S} {b : B} (hb : i b = s ^ 2) : b ∈ X.firstInvariants := by
  have hs : i b ∈ Y.firstInvariants := by
    rw [hb]
    exact Y.squares_le (Algebra.subset_adjoin ⟨s,rfl⟩)
  rw [first_eq_lie] at hs ⊢
  intro v
  apply h.injective
  rw [← Equivariant.on_deriv h.equivariant,map_zero,hs v]

variable {Y : G.AlgebraAction S} {j : G.Involutions →ₐ[K] S}

theorem stationary_square (red : G.Reductive) (hd : Negative d) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) (ho : Omega d w = ∅)
    (h : Normalizes (G.involutionAction red.smooth) Y j) {s : S} {b : G.Involutions}
    (hb : j b = s ^ 2) :
    ∃ a : orbit_normal red x, a ^ 2 = group_inclusion red x (groupRes red x b) := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨a,ha,he⟩ := (G.involutionAction red.smooth).orbitAt_root (atE red x) red.smooth
    (invariant_square h hb)
  have ha' := (involution_invariant red.smooth (expPoint red x).property a).mp ha
  have hv : ∀ v : toralFixed F (expPoint red x).val, Cartier.field G v.val a = 0 := by
    obtain ⟨r⟩ := d.cascadeParameters_exist red
    obtain ⟨hr,_,_,_⟩ := r.manuscript red
    have hi : (expPoint red x).val⁻¹ = (expPoint red x).val :=
      inv_eq_of_mul_eq_one_right (by rw [← sq]; exact (expPoint red x).property)
    have hj : r.n⁻¹ = r.n := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hr)
    obtain ⟨u,hu,hm⟩ := companion_line red hd hn hi (cascade_implements red r) hj
    intro v
    apply G.separating_of_smooth red.smooth
    intro g
    rw [map_zero]
    have ht (t) (ht' : t ∈ F.T.τ.range) (c : K) : family red x u g t c ^ 2 = 1 :=
      family_involutive red x u (hm t ht' c)
    have hc : IsConj (family red x u g 1 1) r.n := by
      rw [family_one]
      exact (isConj_iff.mpr ⟨g,rfl⟩).symm.trans hu
    have h₁ := ht 1 F.T.τ.range.one_mem 1
    obtain ⟨f,q,hq,hf⟩ := trans_fraction h (involutionEval _ h₁)
      (longest_translates red hd (cascade_implements red r) hj h₁ hc) s
    have hf' : f^2 = q^2*b := by
      apply h.injective
      rw [map_pow,map_mul,map_pow,← hf,hb,mul_pow,mul_comm]
    exact field_at red x u g ht he hf' hq v
  have hmem := stationary_of_toral red d x hn ho ha' hv
  refine ⟨⟨a,hmem⟩,Subtype.ext (he.trans ?_)⟩
  exact (compare_pull (G.separating_of_smooth red.smooth) (group_model red x).equiv
    (group_model red x).base b).symm

theorem restrict_orbit (red : G.Reductive) (hd : Negative d) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) (ho : Omega d w = ∅)
    (h : Normalizes (G.involutionAction red.smooth) Y j) :
    ∃ f : S →ₐ[K] orbit_normal red x,
      f.comp j = (group_inclusion red x).comp (groupRes red x) := by
  let := h.target
  let := (group_normalization red x).target
  exact lift_square h.injective h.squares _ (fun _ _ he => stationary_square red hd x hn ho h he)

theorem all_tests [IsDomain R] [IsIntegrallyClosed R] (red : G.Reductive) (hd : Negative d)
    (h : Normalizes (G.involutionAction red.smooth) Y j) (p : G.Involutions →ₐ[K] R) :
    ∃ f : S →ₐ[K] R, f.comp j = p := by
  obtain ⟨x,w,hn,ho,q,hq⟩ := generic_orbit red d p
  obtain ⟨f,hf⟩ := restrict_orbit red hd x hn ho h
  exact ⟨q.comp f,by rw [AlgHom.comp_assoc,hf,hq]⟩

end
end PhaseTwo.Normalize
