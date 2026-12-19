import CharTwo.VertexSchemeUnipotent
import CharTwo.LocalUnipotentFlag

/-!
# Fixed vectors and rational quotients for unipotent groups

The fixed-vector definition of unipotence tests all nonzero finite
rational representations. For the smooth geometric groups in the
radical test we show it agrees with the matrix definition. The forward
construction uses common fixed vectors over K and density in the
coordinate algebra. For the converse we construct rational quotients
and lift fixed lines into a strictly increasing flag.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Bar.FiniteGroup
noncomputable section
set_option autoImplicit false
variable {K A B M : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {D : AffineGroup K B}

/-- Every nonzero finite-dimensional rational representation has a
nonzero invariant vector. Invariance is an equality in the coaction. -/
def FixedVectors (G : AffineGroup K A) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module K M] [Module.Finite K M] [Nontrivial M]
    (V : G.Representation M), ∃ x : M, x ≠ 0 ∧ V.coact x = x ⊗ₜ[K] (1 : A)

theorem fixedVectors_of_unipotent [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (hd : G.separating) (h : G.Unipotent (⊤ : Subgroup (G.Point K))) : G.FixedVectors := by
  intro M _ _ _ _ V
  obtain ⟨n,hn⟩ := Vertex.unipotent_exponent G
  have hu (g : G.Point K) : V.onPoints g ^ (2^n : ℕ) = 1 := by
    rw [←map_pow,hn _ (h g (Subgroup.mem_top g)),map_one]
  obtain ⟨x,hx,hf⟩ := Symbol.unipotent_fixed hu
  refine ⟨x,hx,hd.tensor (fun g => ?_)⟩
  rw [Bar.FiniteGroup.slice_simple]
  change V.onPoints g x = g.eval 1 • x
  rw [hf,map_one,one_smul]

namespace Representation
variable (V : G.Representation M) (W : Submodule K M)

def CoeffStable : Prop := ∀ u : G.Dual, ∀ x ∈ W, V.action u x ∈ W

theorem quotient_rep (h : V.CoeffStable W) :
    ∃ Y : G.Representation (M ⧸ W), V.Intertwines Y W.mkQ := by
  let p := (TensorProduct.map W.mkQ LinearMap.id).comp V.coact
  have hz : W ≤ p.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply slice_ext_right
    intro v
    rw [map_zero]
    change Bar.FiniteGroup.slice v (TensorProduct.map W.mkQ LinearMap.id (V.coact x)) = 0
    rw [Bar.FiniteGroup.slice_map]
    exact (Submodule.Quotient.mk_eq_zero W).mpr (h (Dual.ofLin G v) _ hx)
  let ρ := W.liftQ p hz
  let op (u : G.Dual) := (Bar.FiniteGroup.slice u.lin).comp ρ
  have prop (u : G.Dual) (x : M) : op u (W.mkQ x) = W.mkQ (V.action u x) :=
    Bar.FiniteGroup.slice_map _ _ _
  have h₁ (x : M ⧸ W) : op 1 x = x := by
    obtain ⟨x,rfl⟩ := W.mkQ_surjective x
    rw [prop,map_one,one_apply_eq_self]
  have hm (u v : G.Dual) (x : M ⧸ W) : op (u*v) x = op u (op v x) := by
    obtain ⟨x,rfl⟩ := W.mkQ_surjective x
    rw [prop,prop,prop,map_mul,mul_apply_eq_comp]
  refine ⟨⟨ρ,h₁,?_⟩,(intertwines_all _ _ _).mpr prop⟩
  intro x
  apply slice_ext_right
  intro v
  apply slice_ext_right
  intro u
  rw [Bar.FiniteGroup.slice_map]
  exact (hm (Dual.ofLin G u) (Dual.ofLin G v) x).symm.trans
    (slice_coproduct G (Dual.ofLin G u) (Dual.ofLin G v) _).symm

def Lowers (U : Submodule K M) : Prop :=
  ∀ u : G.Dual, ∀ x ∈ U, V.action u x - u.lin 1 • x ∈ W

variable [Module.Finite K M]

theorem next_line (hf : G.FixedVectors) (h : V.CoeffStable W) (hw : W ≠ ⊤) :
    ∃ x : M, x ∉ W ∧ ∀ u : G.Dual, V.action u x - u.lin 1 • x ∈ W := by
  obtain ⟨x,_,hx⟩ := Set.not_subset.mp (show ¬(⊤ : Submodule K M) ≤ W from
    fun h => hw (top_unique h))
  let : Nontrivial (M ⧸ W) :=
    ⟨W.mkQ x,0,fun h => hx ((Submodule.Quotient.mk_eq_zero W).mp h)⟩
  obtain ⟨Y,hy⟩ := V.quotient_rep W h
  obtain ⟨y,hy',he⟩ := hf _ Y
  obtain ⟨z,rfl⟩ := W.mkQ_surjective y
  refine ⟨z,fun h => hy' ((Submodule.Quotient.mk_eq_zero W).mpr h),fun u => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero W).mp
  change W.mkQ _ = 0
  rw [map_sub,map_smul,←(intertwines_all _ _ _).mp hy u]
  change Bar.FiniteGroup.slice u.lin (Y.coact _) - _ = 0
  rw [he,Bar.FiniteGroup.slice_simple,sub_self]

theorem step_flag (hf : G.FixedVectors) (h : V.CoeffStable W) :
    ∃ U : Submodule K M, V.CoeffStable U ∧ W ≤ U ∧ V.Lowers W U ∧
      (W ≠ ⊤ → Module.finrank K U = Module.finrank K W + 1) := by
  by_cases he : W = ⊤
  · exact ⟨W,h,le_rfl,fun _ _ _ => he ▸ Submodule.mem_top,fun hn => (hn he).elim⟩
  obtain ⟨x,hx,hl⟩ := V.next_line W hf h he
  let U := W ⊔ Submodule.span K {x}
  have hd : V.Lowers W U := by
    intro u y hy
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hc
    rw [map_add,map_smul,smul_add,smul_comm (u.lin 1) r,add_sub_add_comm,←smul_sub]
    exact W.add_mem (W.sub_mem (h u _ hb) (W.smul_mem _ hb)) (W.smul_mem _ (hl u))
  have le : W ≤ U := le_sup_left
  refine ⟨U,?_,le,hd,fun _ => ?_⟩
  · intro u y hy
    have e := U.add_mem (le (hd u _ hy)) (U.smul_mem (u.lin 1) hy)
    rwa [sub_add_cancel] at e
  have hdj : Disjoint W (Submodule.span K {x}) :=
    Submodule.disjoint_span_singleton.mpr fun h => (hx h).elim
  have hx' : x ≠ 0 := fun h => hx (h ▸ W.zero_mem)
  have e := W.finrank_sup_add_finrank_inf_eq (Submodule.span K {x})
  rwa [hdj.eq_bot,Submodule.finrank_eq_zero.mpr rfl,add_zero,finrank_span_singleton hx'] at e

theorem coefficient_flag (hf : G.FixedVectors) :
    ∃ W : ℕ → Submodule K M, W 0 = ⊥ ∧ Monotone W ∧
      (∀ i ≤ Module.finrank K M, Module.finrank K (W i) = i) ∧
      W (Module.finrank K M) = ⊤ ∧ ∀ i, V.Lowers (W i) (W (i+1)) := by
  let S := {U : Submodule K M // V.CoeffStable U}
  have step (U : S) : ∃ T : S, U.val ≤ T.val ∧ V.Lowers U.val T.val ∧
      (U.val ≠ ⊤ → Module.finrank K T.val = Module.finrank K U.val + 1) := by
    obtain ⟨T,ht,h⟩ := V.step_flag U.val hf U.property
    exact ⟨⟨T,ht⟩,h⟩
  choose f he hl hr using step
  have hz : V.CoeffStable ⊥ := by
    intro u x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  let s : ℕ → S := Nat.rec ⟨⊥,hz⟩ (fun _ => f)
  let W (i : ℕ) := (s i).val
  have rank (i : ℕ) (hi : i ≤ Module.finrank K M) : Module.finrank K (W i) = i := by
    induction i with
    | zero => exact Submodule.finrank_eq_zero.mpr rfl
    | succ i ih =>
      specialize ih (by omega)
      have hn : W i ≠ ⊤ := by
        intro he
        rw [he,finrank_top] at ih
        omega
      exact (hr (s i) hn).trans (congrArg (· + 1) ih)
  exact ⟨W,rfl,monotone_nat_of_le_succ fun i => he (s i),rank,
    Submodule.eq_top_of_finrank_eq (rank _ le_rfl),fun i => hl (s i)⟩

end Representation
end
end CharTwo.AffineGroup
