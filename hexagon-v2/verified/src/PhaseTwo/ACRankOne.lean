import PhaseTwo.ACContraction

/-!
# The principal minor on the simple-root cell

For the chosen parameters the Gauss identity determines the normalization. The
restriction to a pair of opposite roots is exactly the expected power of one plus
the product of the two parameters.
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

variable {f : A}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem minor_upper (hf : F.Minor lam f) {u : G.Point K} (hu : u ∈ F.U) (v : G.Point K) :
    (u*v).eval f = v.eval f := by
  have he := congrArg (fun x : A => G.regular x v) (hf.upper _ (unipotents_inv hu))
  change G.regular (G.regularL u⁻¹ f) v = _ at he
  rw [regular_left,inv_inv] at he
  exact he

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem minor_lower (hf : F.Minor lam f) (u : G.Point K) {v : G.Point K} (hv : v ∈ F.Uminus) :
    (u*v).eval f = u.eval f := by
  rw [← G.regular_apply, ← G.regular_right,hf.lower v hv]
  rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem minor_torus (hf : F.Minor lam f) (v : G.Point K) (t : TorusPoints K F.rank) :
    (v*F.T.τ t).eval f = (character (-lam) t : K) * v.eval f := by
  rw [← G.regular_apply, ← G.regular_right,hf.torus t,map_smul,Pi.smul_apply,smul_eq_mul]
  rfl

theorem minor_torus_left (red : G.Reductive) (hd : d.Dominant lam)
    (hf : F.Minor lam f) (t : TorusPoints K F.rank) (v : G.Point K) :
    (F.T.τ t*v).eval f = (character (-lam) t : K) * v.eval f := by
  have ht : G.regularL (F.T.τ t⁻¹) f = (character lam t⁻¹ : K) • f := by
    rw [minor_unique red F d hf (principalMinor_spec red F d _ hd)]
    exact principalMinor_left_torus red F d hd _
  have he := congrArg (fun x : A => G.regular x v) ht
  change G.regular (G.regularL (F.T.τ t⁻¹) f) v = G.regular ((character lam t⁻¹ : K) • f) v at he
  rw [G.regular_left,map_inv,inv_inv,character_inv, map_smul, Pi.smul_apply,smul_eq_mul] at he
  rw [character_neg]
  exact he

theorem minor_conj (red : G.Reductive) (hd : d.Dominant lam)
    (hf : F.Minor lam f) (t : TorusPoints K F.rank) (v : G.Point K) :
    (F.T.τ t*v*(F.T.τ t)⁻¹).eval f = v.eval f := by
  rw [← map_inv,minor_torus hf, minor_torus_left red hd hf,character_inv,← mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

omit [Algebra.FiniteType K A] in
theorem minor_reflected (hf : F.Minor lam f) (r : d.Root a) (ha : a ∈ d.roots)
    {m : ℕ} (hm : Lattice.pair lam (d.coroot a) = m) (s : K) :
    (r.n * r.plus.u s).eval f = s^m := by
  let p := r.plus.path.eval (G.regularL r.n⁻¹ f)
  have he (t : K) : p.eval t = (r.n * r.plus.u t).eval f := by
    unfold p
    rw [← Point.specializeAt_eval,r.plus.path_at,← G.regular_apply,G.regular_left,inv_inv]
    rfl
  have hp : p = X^m := by
    apply poly_units_ext
    intro z
    have h := congrArg (fun u : G.Point K => u.eval f) (r.gauss_shift ha z⁻¹)
    change (r.plus.u _ * r.minus.u _).eval f = (r.n * r.plus.u _ * F.T.τ _).eval f at h
    rw [inv_inv, minor_upper hf (r.positive _), ← one_mul (r.minus.u _),
      minor_lower hf _ (r.negative _), Point.one_eval, Algebra.algebraMap_self_apply, hf.norm,
      minor_torus hf,character_pair,neg_pair,hm,zpow_neg,zpow_natCast] at h
    rw [he,eval_pow,eval_X,← Units.val_pow_eq_pow_val]
    apply mul_left_cancel₀ (Units.ne_zero ((z^m)⁻¹))
    rw [← h,← Units.val_mul,inv_mul_cancel,Units.val_one]
  rw [← he,hp,eval_pow,eval_X]

omit [Algebra.FiniteType K A] in
theorem minor_rank_one (hf : F.Minor lam f) (r : d.Root a) (ha : a ∈ d.roots)
    {m : ℕ} (hm : Lattice.pair lam (d.coroot a) = m) (c s : K) :
    (r.minus.u c * r.plus.u s).eval f = (1+c*s)^m := by
  by_cases hc : c = 0
  · rw [hc,r.minus.zero,one_mul, ← mul_one (r.plus.u s), minor_upper hf (r.positive _),
      Point.one_eval,Algebra.algebraMap_self_apply,hf.norm,zero_mul,add_zero,one_pow]
  let z := Units.mk0 c hc
  let t := cocharacter (d.coroot a) z
  let v := (↑(z⁻¹) : K) + s
  have he : F.T.τ t * r.plus.u v = r.plus.u ((character a t : K)*v) * F.T.τ t :=
    mul_inv_eq_iff_eq_mul.mp (r.plus.scales t v)
  have h : r.minus.u c * r.plus.u s =
      r.plus.u (↑(z⁻¹) : K) * (r.n * r.plus.u ((character a t : K)*v) * F.T.τ t) := by
    change r.minus.u (z : K) * r.plus.u s = _
    rw [r.gauss z, mul_assoc _ (r.plus.u _), ← r.plus.add, mul_assoc _ (F.T.τ _)]
    change _ * (F.T.τ t * r.plus.u v) = _
    rw [he]
    simp only [mul_assoc]
  rw [h,minor_upper hf (r.positive _),minor_torus hf,minor_reflected hf r ha hm]
  unfold t v
  rw [character_pair, character_pair,neg_pair, hm, zpow_neg,zpow_natCast,
    (d.reflection _ ha).1, zpow_ofNat, Units.val_pow_eq_pow_val, ← inv_pow,
    Units.val_pow_eq_pow_val, ← mul_pow]
  congr 1
  rw [← mul_assoc, pow_two, ← mul_assoc, show (↑(z⁻¹) : K) * z = 1 from z.inv_val,one_mul,mul_add,
    show (z : K) * (↑(z⁻¹) : K) = 1 from z.val_inv]
  rfl

theorem minor_simple_cell (red : G.Reductive) (hd : d.Dominant lam)
    (hf : F.Minor lam f) (p : d.RootGroups) (ha : a ∈ d.roots)
    (hs : a ∈ simpleRoots d.roots)
    {m : ℕ} (hm : Lattice.pair lam (d.coroot a) = m)
    {v : G.Point K} (hv : v ∈ F.Uminus) :
    ∃ c : K, ∀ s : K, (v * (p.root a ha).plus.u s).eval f = (1+c*s)^m := by
  obtain ⟨rank,hnd⟩ := root_structure K G red F d
  obtain ⟨η,he,ht⟩ := simple_face rank.support hnd hs
  obtain ⟨c,w,hw,rfl⟩ := lower_retract p ha η he ht hv
  let r := p.root a ha
  refine ⟨c,fun s => ?_⟩
  let u := r.minus.u c * r.plus.u s
  have hcomm (z : Kˣ) : Commute (F.T.τ (cocharacter η z)) u :=
    (commute_parameter r.minus (by rw [neg_pair,he,neg_zero]) c z).mul_right
      (commute_parameter r.plus he s z)
  have hc := contract_value hw (G.regularR u f) (by
    intro z g
    rw [← G.regular_apply,G.regular_right,
      ← G.regular_apply (G.regularR u f) g,G.regular_right]
    change (F.T.τ (cocharacter η z) * g * (F.T.τ (cocharacter η z))⁻¹ * u).eval f = (g*u).eval f
    rw [mul_assoc _ _ u, (hcomm z).inv_left.eq, ← mul_assoc, mul_assoc _ g,
      minor_conj red hd hf])
  rw [← G.regular_one, ← G.regular_apply,G.regular_right,G.regular_right,one_mul] at hc
  rw [mul_assoc]
  exact hc.trans (minor_rank_one hf r ha hm c s)

end
end CharTwo.PhaseTwo.AC
