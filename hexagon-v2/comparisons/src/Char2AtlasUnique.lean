import Char2AtlasOrbit

/-! Agreement just on the original functions on the nonempty open orbit
determines the operator on every open, including boundary neighborhoods. -/
namespace Char2Atlas
open TopologicalSpace
open PhaseTwo.ManuscriptEmbedding (Extension)
noncomputable section
set_option autoImplicit false

variable {K E Y R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {L : Y → Subalgebra K E} {O U V : Opens Y} {e : ℕ}

/-- A section on a nonempty open of a preirreducible space represents one rational function. -/
theorem constant_field [PreirreducibleSpace Y] (s : Sec L U) (x y : U) : s.val x = s.val y := by
  obtain ⟨V, hv, iv, ev⟩ := sec_locally s x
  obtain ⟨W, hw, iw, ew⟩ := sec_locally s y
  obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter V.isOpen W.isOpen ⟨_, hv⟩ ⟨_, hw⟩
  exact (ev ⟨z, iv hz⟩ hz).symm.trans (ew ⟨z, iw hz'⟩ hz')

theorem dense_ext [PreirreducibleSpace Y] (ho : (O : Set Y).Nonempty)
    {s t : Sec L U} (h : ∀ x : U, x.val ∈ O → s.val x = t.val x) : s = t := by
  apply sec_ext
  intro y
  obtain ⟨x, hx, hx'⟩ := nonempty_preirreducible_inter U.isOpen O.isOpen ⟨y.val, y.property⟩ ho
  exact (constant_field s y ⟨x, hx⟩).trans
    ((h ⟨x, hx⟩ hx').trans (constant_field t ⟨x, hx⟩ y))

variable [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E]

namespace OrbitOpen
variable (o : OrbitOpen R L O)

/-- The only input for a competitor is agreement on the coordinates from R. -/
theorem unique [PreirreducibleSpace Y] (ho : (O : Set Y).Nonempty)
    {σ τ : Operator L e}
    (h : ∀ r, σ.app O (baseOn o.regular le_rfl r) = τ.app O (baseOn o.regular le_rfl r)) :
    σ = τ := by
  have happ : σ.app = τ.app := by
    funext U
    apply AddMonoidHom.ext
    intro s
    apply dense_ext ho
    intro x hx
    obtain ⟨W, hw, i, j, a, b, hb, he⟩ := o.present hx x.property s
    let t := baseOn o.regular j b
    have hmul : t ^ (2 ^ e) * restrict i s = baseOn o.regular j (b ^ (2 ^ e - 1) * a) := by
      rw [map_mul, map_pow, ← he, ← mul_assoc, mul_right_comm, ← pow_succ,
          Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide : 0 < (2 : ℕ)))]
    have heq : σ.app W (t ^ (2 ^ e) * restrict i s) = τ.app W (t ^ (2 ^ e) * restrict i s) := by
      rw [hmul]
      have hv := congrArg (restrict (L := L) j) (h (b ^ (2 ^ e - 1) * a))
      rw [σ.natural, τ.natural, baseOn_restrict] at hv
      exact hv
    rw [σ.linear, τ.linear, ← σ.natural, ← τ.natural] at heq
    exact congrArg (fun v : Sec L W => v.val ⟨x.val, hw⟩) (hb.mul_left_cancel heq)
  cases σ
  cases τ
  congr

theorem agrees_base {σ : Operator L 1} {C : R →+ R} {D : E →+ E} (he : Extension C D)
    (hσ : ∀ U (s : Sec L U) (x : U), (σ.app U s).val x = D (s.val x)) (r : R) :
    σ.app O (baseOn o.regular le_rfl r) = baseOn o.regular le_rfl (C r) :=
  sec_ext fun x => (hσ _ _ x).trans (he.base r)

theorem unique_extension [PreirreducibleSpace Y] (ho : (O : Set Y).Nonempty)
    {σ : Operator L 1} {C : R →+ R} {D : E →+ E} (he : Extension C D)
    (hσ : ∀ U (s : Sec L U) (x : U), (σ.app U s).val x = D (s.val x)) :
    ∃! τ : Operator L 1, ∀ r, τ.app O (baseOn o.regular le_rfl r) =
      baseOn o.regular le_rfl (C r) :=
  ⟨σ, o.agrees_base he hσ, fun _ ht =>
    o.unique ho (fun r => (ht r).trans (o.agrees_base he hσ r).symm)⟩

end OrbitOpen
end
end Char2Atlas
