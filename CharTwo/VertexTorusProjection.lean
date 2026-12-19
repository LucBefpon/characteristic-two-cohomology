import CharTwo.VertexTorusTransport

/-!
# An extremal projection simultaneously on a module and its dual

Choose a cocharacter separating all weights of the given action.
The projection on its least weight is a projective limit. Its transpose
is a projective limit in the dual, using the inverse cocharacter.
No dominance order or one-dimensional weight space is assumed.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open Symbol CharTwo.Lattice Polynomial
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {r n : ℕ}
    {π : Action K (G.Point K) V} {T : G.Torus r}

def testDual (π : Action K (G.Point K) V) : Action K (G.Point K) (Module.Dual K V) where
  toFun b := (π b⁻¹).dualMap
  map_one' := by rw [inv_one,map_one];rfl
  map_mul' b c := by rw [mul_inv_rev,map_mul];rfl

theorem testDual_apply (g : G.Point K) (f : Module.Dual K V) (x : V) :
    testDual π g f x = f (π g⁻¹ x) := rfl

theorem testDual_regular [Module.Finite K V] (h : Flag.RegularCoefficients π) :
    Flag.RegularCoefficients (testDual π) := by
  intro f e
  obtain ⟨x,rfl⟩ := (Module.evalEquiv K V).surjective f
  obtain ⟨a,ha⟩ := h e x
  exact ⟨G.σ a,fun b => by rw [← Point.inv_eval];exact ha b⁻¹⟩

structure LimitProjection (T : G.Torus r) (π : Action K (G.Point K) V) where
  p : Module.End K V
  ne : p ≠ 0
  idem : ∀ x, p (p x) = p x
  weight : ∀ t ∈ T.τ.range, ∃ c : K, (∀ x, π t (p x) = c • p x) ∧
    ∀ x, p (π t x) = c • p x
  limit : ∀ x, OrbitLimit π x (p x)
  dual : ∀ e : Module.Dual K V, OrbitLimit (testDual π) e (e.comp p)

theorem projection_polynomial (T : G.Torus r)
    (b : Module.Basis (Fin n) K V) (w : Fin n → Lattice r)
    (hw : ∀ i t, π (T.τ t) (b i) = (character (w i) t : K) • b i)
    (η a : Lattice r) (ha : ∀ i, Lattice.pair a η ≤ Lattice.pair (w i) η)
    (he : ∀ i, Lattice.pair (w i) η = Lattice.pair a η → w i = a)
    (p : Module.End K V) (hp : ∀ i, p (b i) = if w i = a then b i else 0)
    (x : V) (e : Module.Dual K V) :
    ∃ f : K[X], f.eval 0 = e (p x) ∧ ∀ z : Kˣ,
      f.eval (z : K) = ((z ^ (-Lattice.pair a η) : Kˣ) : K) *
        e (π (T.τ (cocharacter η z)) x) := by
  classical
  let m := Lattice.pair a η
  let d (i : Fin n) := (Lattice.pair (w i) η - m).toNat
  refine ⟨∑ i, X^(d i) * C (b.repr x i * e (b i)),?_,fun z => ?_⟩
  · conv_rhs => rw [← b.sum_repr x,map_sum,map_sum]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul,eval_pow,eval_X,eval_C,map_smul,map_smul,hp]
    by_cases hii : w i = a
    · simp [d,m,hii]
    have hl : m < Lattice.pair (w i) η := lt_of_le_of_ne (ha i) fun h => hii (he i h.symm)
    have hn : d i ≠ 0 := by unfold d;omega
    simp [hii,zero_pow hn]
  conv_rhs => rw [← b.sum_repr x,map_sum,map_sum,Finset.mul_sum]
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_pow,eval_X,eval_C,map_smul,hw,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,character_pair,← Units.val_pow_eq_pow_val,← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr (ha i)),sub_eq_add_neg,zpow_add,Units.val_mul]
  ring

theorem projection_basis [Module.Finite K V] (T : G.Torus r)
    (b : Module.Basis (Fin n) K V) (w : Fin n → Lattice r)
    (hw : ∀ i t, π (T.τ t) (b i) = (character (w i) t : K) • b i)
    (η : Lattice r) (j : Fin n) (ha : ∀ i, Lattice.pair (w j) η ≤ Lattice.pair (w i) η)
    (he : ∀ i, Lattice.pair (w i) η = Lattice.pair (w j) η → w i = w j) :
    Nonempty (LimitProjection T π) := by
  classical
  let p := b.constr K (fun i => if w i = w j then b i else 0)
  have hp (i) : p (b i) = if w i = w j then b i else 0 := Module.Basis.constr_basis _ _ _ _
  have h := T.projection_polynomial b w hw η (w j) ha he p hp
  refine ⟨p,?_,?_,?_,fun x => ⟨fun z => T.τ (cocharacter η z),fun z => ↑(z ^ (-Lattice.pair (w j) η)),h x⟩,
    fun e => ⟨fun z => (T.τ (cocharacter η z))⁻¹,fun z => ↑(z ^ (-Lattice.pair (w j) η)),?_⟩⟩
  · intro hn
    exact b.ne_zero j (by simpa only [ite_true,LinearMap.zero_apply] using ((hp j).symm.trans
      (LinearMap.congr_fun hn (b j))))
  · have hid : p.comp p = p := by
      apply b.ext
      intro i
      rw [LinearMap.comp_apply,hp]
      split
      · rename_i hi
        exact (hp _).trans (ite_eq_left hi)
      exact map_zero p
    exact fun x => LinearMap.congr_fun hid x
  · rintro _ ⟨t,rfl⟩
    let c : K := character (w j) t
    have hl : (π (T.τ t)).comp p = c • p := by
      apply b.ext
      intro i
      rw [LinearMap.comp_apply,LinearMap.smul_apply,hp]
      split
      · rename_i hi
        rw [hw,hi]
      rw [map_zero,smul_zero]
    have hr : p.comp (π (T.τ t)) = c • p := by
      apply b.ext
      intro i
      rw [LinearMap.comp_apply,LinearMap.smul_apply,hw,map_smul,hp]
      split
      · rename_i hi
        rw [hi]
      rw [smul_zero,smul_zero]
    exact ⟨c,LinearMap.congr_fun hl,LinearMap.congr_fun hr⟩
  intro f
  obtain ⟨x,rfl⟩ := (Module.evalEquiv K V).surjective f
  obtain ⟨q,hq,hq'⟩ := h x e
  exact ⟨q,hq,fun z => by
    change _ = _ * testDual π _ e x
    rw [testDual_apply,inv_inv]
    exact hq' _⟩

theorem limitProjection [Module.Finite K V] [Nontrivial V] [Infinite K] (T : G.Torus r)
    (reg : Flag.RegularCoefficients π) : Nonempty (LimitProjection T π) := by
  classical
  obtain ⟨b,w,hw⟩ := T.weight_basis reg (Module.finBasis K V)
  obtain ⟨η,hη⟩ := separates (Finset.univ.image w)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => Lattice.pair (w i) η)
    ⟨⟨0,Module.finrank_pos⟩,Finset.mem_univ _⟩
  exact T.projection_basis b w hw η j (fun i => hj i (Finset.mem_univ _))
    (fun i => hη (Finset.mem_image_of_mem w (Finset.mem_univ i))
      (Finset.mem_image_of_mem w (Finset.mem_univ j)))

end CharTwo.AffineGroup.Torus
