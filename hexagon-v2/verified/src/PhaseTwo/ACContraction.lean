import PhaseTwo.ACChart
import LeviCheck.PositionGeneration
import CharTwo.HighestCoefficients

/-!
# A simple-root face of the lower cell

Contract the lower radical toward a specified negative simple root subgroup. This
reduces calculation of the principal minor along the corresponding positive group
to a rank-one identity. No ordered coordinates on the unipotent radical are needed.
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

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem contract_normalizes {η : F.Y} {u v : G.Point K}
    (hu : ∀ z : Kˣ, Commute (F.T.τ (cocharacter η z)) u)
    (hv : F.Contracts η v) : F.Contracts η (u * v * u⁻¹) := by
  intro f
  obtain ⟨p,hp,he⟩ := hv (G.regularL u⁻¹ (G.regularR u⁻¹ f))
  refine ⟨p,?_,fun z => ?_⟩
  · rw [hp, ← G.regular_one,G.regular_left,G.regular_right,inv_inv,mul_one,mul_inv_cancel,
      G.regular_one]
  rw [he, ← G.regular_apply,G.regular_left,G.regular_right, inv_inv]
  let t := F.T.τ (cocharacter η z)
  have htu : t * u = u * t := (hu z).eq
  have heq : u * (t * v * t⁻¹) * u⁻¹ = t * (u * v * u⁻¹) * t⁻¹ := by
    rw [← mul_assoc, ← mul_assoc, ← htu, mul_assoc t u, mul_assoc, mul_assoc,
      (hu z).inv_left.inv_right.eq]
    simp only [mul_assoc,t]
  exact congrArg (fun g : G.Point K => g.eval f) heq

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem commute_parameter {η : F.Y} (p : F.Parameter a) (h : Lattice.pair a η = 0)
    (s : K) (z : Kˣ) : Commute (F.T.τ (cocharacter η z)) (p.u s) := by
  have he := p.scales (cocharacter η z) s
  rw [character_pair,h,zpow_zero,Units.val_one,one_mul] at he
  exact mul_inv_eq_iff_eq_mul.mp he

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem simple_face (hs : d.RootSupport) (hd : d.NoDouble)
    (ha : a ∈ simpleRoots d.roots) :
    ∃ η : F.Y, Lattice.pair a η = 0 ∧
      ∀ b ∈ d.roots, a ≠ b → 0 < Lattice.pair (-b) η := by
  let η := d.height a • d.coroot a - (d.twiceRho + d.twiceRho)
  have hη (x : F.P) : Lattice.pair x η =
      -(d.height x + d.height (d.rootReflection a x)) := by
    have he (u v : F.P) : Lattice.pair u v = Lattice.pair v u :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    unfold η
    rw [he, sub_pair, smul_pair, add_pair, he (d.coroot _),
      he d.twiceRho, reflection_apply, height, height, height, sub_pair, smul_pair]
    ring
  refine ⟨η,?_,fun b hb hn => ?_⟩
  · rw [hη,reflection_apply,(d.reflection _ (mem_simpleRoots.mp ha).1).1,
      height,height, sub_pair, smul_pair]
    ring
  · rw [neg_pair,hη,neg_neg]
    exact add_pos (hs.positive _ hb) (hs.positive _ (hs.simple_reflects hd ha hb hn))

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem lower_retract (p : d.RootGroups) (ha : a ∈ d.roots)
    (η : F.Y) (haη : Lattice.pair a η = 0)
    (hη : ∀ b ∈ d.roots, a ≠ b → 0 < Lattice.pair (-b) η)
    {v : G.Point K} (hv : v ∈ F.Uminus) :
    ∃ c : K, ∃ w : G.Point K, F.Contracts η w ∧ v = w * (p.root a ha).minus.u c := by
  let m := (p.root a ha).minus
  have hh := p.lower hv
  clear hv
  induction hh using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨b,hb,t,rfl⟩ := hx
    by_cases hn : a = b
    · subst b
      exact ⟨t,1,F.contracts_one η,(one_mul _).symm⟩
    exact ⟨0,_,(p.root b hb).minus.contracted η (hη b hb hn) t, by rw [m.zero,mul_one]⟩
  | one => exact ⟨0,1,F.contracts_one η,by rw [m.zero,mul_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c,v,hv,rfl⟩ := hx
    obtain ⟨e,w,hw,rfl⟩ := hy
    have hc := commute_parameter m (by rw [neg_pair,haη,neg_zero]) c
    refine ⟨c+e,_,hv.mul (contract_normalizes hc hw),?_⟩
    rw [m.add]
    simp only [mul_assoc,inv_mul_cancel_left]
    rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem contract_value {η : F.Y} {w : G.Point K} (hw : F.Contracts η w)
    (f : A) (hf : ∀ (z : Kˣ) (u : G.Point K),
      (F.T.τ (cocharacter η z) * u * (F.T.τ (cocharacter η z))⁻¹).eval f = u.eval f) :
    w.eval f = G.ε f := by
  obtain ⟨p,hp,he⟩ := hw f
  have h : p = C (w.eval f) := poly_units_ext fun z => by rw [he,hf,eval_C]
  rwa [h,eval_C] at hp

end
end CharTwo.PhaseTwo.AC
