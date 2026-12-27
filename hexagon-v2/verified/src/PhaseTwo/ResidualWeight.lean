import PhaseTwo.ResidualHopf
import CharTwo.SymbolTorusProjection
import CharTwo.SymbolSchemeTorus
import CharTwo.SymbolFlag

/-!
# Homogeneous coordinates along central torus fibres

Each character lifts to an eigenfunction taking the value one at the
identity. The eigenfunction formula holds over every test algebra.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.Lattice
variable [Infinite K] {r : ℕ} {T : G.Torus r} {a b : A} {i j : Lattice r}

def Weight (T : G.Torus r) (i : Lattice r) (a : A) : Prop :=
  ∀ t, G.rightPull (T.τ t) a = (character i t : K) • a

theorem split (T : G.Torus r) : T.testWeights.Split G.regularR := by
  have h := T.testSplit G.rightRegular.rep
  rwa [G.rightRegular_points] at h

theorem weight_component (T : G.Torus r) (i : Lattice r) (a : A) :
    Weight T i ((split T).proj i a) := T.test_eig_iff.mp ((split T).weight_proj i a)

theorem Weight.test (ha : Weight T i a) (x : G.Point R) (t : Fin r → Rˣ) :
    (x * T.splitMap.hom R t).eval a = ((∏ j, t j ^ i j : Rˣ) : R) * x.eval a := by
  have h : Representation.restrictCoefficients T.τ.range G.rightRegular.rep a =
      a ⊗ₜ[K] T.characterCoord i := by
    rw [Representation.eigen_iff_ground T.τ.range G.rightRegular.rep T.closed,G.rightRegular_points]
    rintro _ ⟨u,rfl⟩
    exact (ha u).trans (congrArg (· • a) (T.characterCoord_eval i u).symm)
  let y := (T.chartEquiv R).symm t
  have e := (AlgebraAction.eigen_iff_test T.τ.range G.rightRegular _ _).mp h R x.eval y
  change (x * T.splitMap.hom R t).eval a = y.eval (T.characterCoord i) * x.eval a at e
  have hy : T.chartOn R y = t := (T.chartEquiv R).apply_symm_apply t
  rw [T.chartOn_eval,hy] at e
  exact e

omit [Infinite K] in
theorem Weight.mul (ha : Weight T i a) (hb : Weight T j b) : Weight T (i+j) (a*b) := by
  intro t
  rw [map_mul,ha t,hb t,character_add,Units.val_mul,smul_mul_assoc,mul_smul_comm,mul_smul]

omit [Infinite K] in
theorem Weight.pow (ha : Weight T i a) (m : ℕ) : Weight T (m • i) (a^m) := by
  induction m with
  | zero => intro t; simp
  | succ m ih => rw [succ_nsmul,pow_succ]; exact ih.mul ha

omit [Infinite K] in
theorem weight_one (T : G.Torus r) : Weight T 0 1 := by intro t; simp

omit [Infinite K] in
theorem zero_iff : Weight T 0 a ↔ a ∈ G.rightInvariants T.τ.range := by
  simp only [Weight, character_zero, Units.val_one, one_smul]
  exact ⟨fun h _ ⟨t,ht⟩ => ht ▸ h t,fun h t => h _ ⟨t,rfl⟩⟩

omit [Infinite K] in
theorem Weight.cancel (ha : Weight T i a) (hb : Weight T (-i) b) :
    a*b ∈ G.rightInvariants T.τ.range := zero_iff.mp (by simpa only [add_neg_cancel] using ha.mul hb)

theorem homogeneous (T : G.Torus r) (i : Lattice r) :
    ∃ f, Weight T i f ∧ G.ε f = 1 := by
  classical
  obtain ⟨a,ha⟩ := T.character_regular i
  let S := insert i ((split T).support a)
  have hsum : ∑ j ∈ S, (split T).proj j a = a := by
    refine Eq.trans ?_ ((split T).sum_proj a)
    exact (Finset.sum_subset (Finset.subset_insert _ _) fun _ _ h => (split T).zero_outside h).symm
  refine ⟨_,weight_component T i a,?_⟩
  let f := fun j => G.ε ((split T).proj j a)
  let g := fun j => if j = i then (1 : K) else 0
  have he (t : TorusPoints K r) :
      ∑ j ∈ S, (character j t : K) • f j = ∑ j ∈ S, (character j t : K) • g j := by
    calc
      _ = G.ε (G.rightPull (T.τ t) a) := by
        conv_rhs => rw [← hsum,map_sum,map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [weight_component T j a t,map_smul]
      _ = (T.τ t).eval a := by
        change (1 : G.Point K).eval _ = _
        rw [translate,one_mul]
      _ = _ := by simp [ha,g,S]
  simpa only [g,f,ite_true] using coefficient_eq S f g he i (Finset.mem_insert_self _ _)

theorem reynolds (T : G.Torus r) :
    ∃ p : A →ₗ[G.rightInvariants T.τ.range] G.rightInvariants T.τ.range, p 1 = 1 := by
  let d := split T
  let B := G.rightInvariants T.τ.range
  have hp (x) : d.proj 0 x ∈ B := zero_iff.mp (weight_component T 0 x)
  let p : A →ₗ[B] B :=
    { toFun x := ⟨d.proj 0 x, hp x⟩
      map_add' x y := Subtype.ext (map_add _ _ _)
      map_smul' b x := by
        let f := LinearMap.mul K A b.val
        apply Subtype.ext
        refine (d.natural d f ?_ 0 x).symm
        intro t ht y
        change b.val * G.rightPull t y = G.rightPull t (b.val*y)
        rw [map_mul,b.property t ht] }
  exact ⟨p,Subtype.ext (d.proj_same (T.test_eig_iff.mpr (weight_one T)))⟩

end
end PhaseTwo.Residual
