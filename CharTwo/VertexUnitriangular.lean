import CharTwo.VertexUnipotentFixed
import CharTwo.VertexRationalExact

/-!
# Unitriangularity over all commutative algebras

A single complete flag over K works after arbitrary extension of
scalars. Its successive differences lower the flag, so nilpotence holds
with bound the dimension of the representation.
-/
namespace CharTwo.AffineGroup.Representation
open scoped TensorProduct
open Bar.FiniteGroup
noncomputable section
set_option autoImplicit false
variable {K A M S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {V : G.Representation M} {W U : Submodule K M}

theorem Lowers.quotient (h : V.Lowers W U) {x : M} (hx : x ∈ U) :
    TensorProduct.map W.mkQ LinearMap.id (V.coact x) = W.mkQ x ⊗ₜ[K] (1 : A) := by
  apply slice_ext_right
  intro u
  rw [Bar.FiniteGroup.slice_map,Bar.FiniteGroup.slice_simple]
  have e : W.mkQ (V.action (Dual.ofLin G u) x - u 1 • x) = 0 :=
    (Submodule.Quotient.mk_eq_zero W).mpr (h (Dual.ofLin G u) x hx)
  rw [map_sub,map_smul,sub_eq_zero] at e
  exact e

theorem Lowers.test (h : V.Lowers W U) (g : G.Point S)
    (z : S ⊗[K] M) (hz : z ∈ (U.subtype.baseChange S).range) :
    (V.onTest S g-1) z ∈ (W.subtype.baseChange S).range := by
  have ex : Function.Exact W.subtype W.mkQ :=
    LinearMap.exact_iff.mpr (by rw [Submodule.range_subtype,Submodule.ker_mkQ])
  apply (exact_test S ex W.mkQ_surjective _).mp
  obtain ⟨z,rfl⟩ := hz
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,zero_add]
  | tmul s x =>
    have he (t : M ⊗[K] A) :
        W.mkQ.baseChange S (specialize g.eval.toLinearMap t) =
          specialize g.eval.toLinearMap (TensorProduct.map W.mkQ LinearMap.id t) := by
      induction t using TensorProduct.inductionOn with
      | add t w ht hw => simp only [map_add,ht,hw]
      | tmul m a => rw [specialize_tmul,LinearMap.baseChange_tmul,TensorProduct.map_tmul];rfl
    rw [LinearMap.baseChange_tmul,LinearMap.sub_apply,one_apply_eq_self,map_sub,
      onTest_tmul,map_smul,he,Submodule.subtype_apply,h.quotient x.property,specialize_tmul,
      LinearMap.baseChange_tmul,TensorProduct.smul_tmul',smul_eq_mul]
    change (s * g.eval 1) ⊗ₜ[K] W.mkQ x.val - _ = 0
    rw [map_one,mul_one,sub_self]

/-- An ascending complete K-flag with trivial successive actions over
every test algebra. This is the basis-free unitriangular matrix test. -/
def Unitriangular (V : G.Representation M) : Prop :=
  ∃ W : ℕ → Submodule K M, W 0 = ⊥ ∧ Monotone W ∧
    (∀ i ≤ Module.finrank K M, Module.finrank K (W i) = i) ∧ W (Module.finrank K M) = ⊤ ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (i : ℕ)
      (z : S ⊗[K] M), z ∈ ((W (i+1)).subtype.baseChange S).range →
        (V.onTest S g-1) z ∈ ((W i).subtype.baseChange S).range

theorem unitriangular [Module.Finite K M] (V : G.Representation M) (h : G.FixedVectors) :
    V.Unitriangular := by
  obtain ⟨W,h₀,hm,hr,ht,hl⟩ := V.coefficient_flag h
  exact ⟨W,h₀,hm,hr,ht,fun _ _ _ g i => (hl i).test g⟩

theorem Unitriangular.power (h : V.Unitriangular) (g : G.Point S) :
    (V.onTest S g-1)^(Module.finrank K M) = 0 := by
  obtain ⟨W,h₀,_,_,ht,hl⟩ := h
  let d := (V.onTest S g-1)
  have he (i : ℕ) (z : S ⊗[K] M) (hz : z ∈ ((W i).subtype.baseChange S).range) :
      (d^i) z = 0 := by
    induction i generalizing z with
    | zero =>
      have h : (⊥ : Submodule K M).subtype = 0 :=
        LinearMap.ext fun x => (Submodule.mem_bot K).mp x.property
      rw [h₀,h,LinearMap.baseChange_zero,LinearMap.range_zero,Submodule.mem_bot] at hz
      rw [hz,map_zero]
    | succ i ih =>
      rw [pow_succ,mul_apply_eq_comp]
      exact ih _ (hl S g i z hz)
  apply LinearMap.ext
  intro z
  apply he
  rw [ht]
  have hs : Function.Surjective (⊤ : Submodule K M).subtype :=
    fun x => ⟨⟨x,Submodule.mem_top⟩,rfl⟩
  exact LinearMap.baseChange_surjective S hs z

end
end CharTwo.AffineGroup.Representation
