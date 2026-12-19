import CharTwo.VertexTorusFibres

/-!
# Elements in all the Borels through a torus

A connected family of unipotents through the identity in every such
Borel fixes all the indicated coordinates of a simple representation.
Constancy in the fibers forces the family to act trivially. Consequently
its normal closure acts trivially on every simple rational module.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open Symbol
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {r : ℕ}
    {π : Action K (G.Point K) V} {T : G.Torus r} {D : Set V}
    {E : Set (Module.Dual K V)} {X : Set (G.Point K)}

structure Common (T : G.Torus r) (X : Set (G.Point K)) : Prop where
  connected : G.Connected X
  one : 1 ∈ X
  power : ∀ x ∈ X, ∃ n : ℕ, x^(2^n : ℕ) = 1
  all : ∀ B : Subgroup (G.Point K), G.Borel B → T.τ.range ≤ B → X ⊆ (B : Set (G.Point K))

theorem unipotent_line [CharP K 2] {x : V} {g : G.Point K} (hx : x ≠ 0)
    (hg : g ∈ Projective.line π x) (hp : ∃ n : ℕ, g^(2^n : ℕ) = 1) :
    π g x = x := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨c,hc⟩ := hg
  have h (m : ℕ) : π (g^m) x = c^m • x := by
    induction m with
    | zero => rw [pow_zero,pow_zero,map_one,one_apply_eq_self,one_smul]
    | succ m ih =>
      rw [pow_succ,map_mul,mul_apply_eq_comp,hc,map_smul,ih,smul_smul,pow_succ',mul_comm c]
  have he := h (2^n)
  rw [hn,map_one,one_apply_eq_self] at he
  have h1 : c = 1 := by
    apply iterateFrobenius_inj K 2 n
    rw [map_one,iterateFrobenius_def]
    exact smul_left_injective K hx (he.symm.trans (one_smul K x).symm)
  rw [hc,h1,one_smul]

namespace Common

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] [Module.Finite K V]
    (h : T.Common X) (adj : T.Adjust)
include h adj

theorem fixed_line (k : ClosedOrbit π D) {x : V} (hx : x ∈ T.fixedLines π D)
    {g : G.Point K} (hg : g ∈ X) : π g x = x := by
  by_cases hn : x = 0
  · rw [hn,map_zero]
  obtain ⟨B,hB,ht,hb⟩ := adj.fixed_line_borel k hx hn
  exact unipotent_line hn (hb (h.all B hB ht hg)) (h.power g hg)

theorem fixed_coordinates (k : ClosedOrbit (testDual π) E) :
    X ⊆ (coordinateGroup π (T.fixedLines (testDual π) E) : Set (G.Point K)) := by
  intro g hg e he x
  have hv := LinearMap.congr_fun (h.fixed_line adj k he hg) (π g x)
  rw [testDual_apply,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at hv
  exact hv.symm

theorem acts (reg : Flag.RegularCoefficients π) (hs : SimpleAction π) :
    X ⊆ (π.ker : Set (G.Point K)) := by
  intro g hg
  rw [SetLike.mem_coe,MonoidHom.mem_ker]
  cases subsingleton_or_nontrivial V with
  | inl hsub => exact LinearMap.ext fun _ => hsub.elim _ _
  | inr hnt =>
    obtain ⟨D,hD⟩ := exists_orbit reg
    obtain ⟨E,hE⟩ := exists_orbit (testDual_regular reg)
    have hB := subset_neutral (h.fixed_coordinates adj hE) h.connected h.one
    apply sub_eq_zero.mp
    apply LinearMap.ker_eq_top.mp
    apply hD.spans hs
    intro x hx
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero]
    by_cases hn : x = 0
    · rw [hn,map_zero]
    exact coordinateGroup_fixes hD (fun _ hy => adj.coordinates hD hE hs hy) hx hn (hB hg)

theorem normal_acts (reg : Flag.RegularCoefficients π) (hs : SimpleAction π)
    {g : G.Point K} (hg : g ∈ Subgroup.normalClosure X) : π g = 1 :=
  MonoidHom.mem_ker.mp (Subgroup.normalClosure_le_normal (h.acts adj reg hs) hg)

end Common

end CharTwo.AffineGroup.Torus
