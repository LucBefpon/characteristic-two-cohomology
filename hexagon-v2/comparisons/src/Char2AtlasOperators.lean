import Char2AtlasFractions
import CharTwo.VertexFRegular

/-! Restriction-compatible Frobenius-linear operators and uniqueness of descent. -/
namespace Char2Atlas
open TopologicalSpace
open CharTwo.Vertex.FRegular PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
  {T : Subalgebra K E} {L : Y → Subalgebra K E} {U V : Opens Y} {e : ℕ}
  {D : E →+ E}

/-- A map F^e_* O → O. The underlying map on the space is the identity. -/
structure Operator (L : Y → Subalgebra K E) (e : ℕ) where
  app : ∀ U : Opens Y, Sec L U →+ Sec L U
  natural : ∀ {U V : Opens Y} (i : V ≤ U) (s : Sec L U),
    restrict i (app U s) = app V (restrict i s)
  linear : ∀ U : Opens Y, FLinear e (app U)

/-- The square of a rational denominator is the case e = 1. -/
theorem clear_power {z a b : E} (h : z * b = a) (e : ℕ) :
    b ^ (2 ^ e) * z = b ^ (2 ^ e - 1) * a := by
  rw [← h, ← mul_assoc, mul_right_comm, ← pow_succ,
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide : 0 < (2 : ℕ)))]

theorem localIdeal_preserve {P J : Ideal T} (hd : FLinear e D)
    (hj : ∀ a ∈ J, ∃ u ∈ J, D (a : E) = (u : E))
    {z : E} (hz : LocalIdeal P J z) : LocalIdeal P J (D z) := by
  obtain ⟨b, a, hb, he, ha⟩ := hz
  obtain ⟨u, hu, hv⟩ := hj _ (J.mul_mem_left (b ^ (2 ^ e - 1)) ha)
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, ← clear_power he e, hd] at hv
  exact ⟨b, u, hb, (mul_comm ..).trans hv, hu⟩

theorem germ_preserve {P : Ideal T} (hd : FLinear e D) (ht : ∀ a : T, D a ∈ T)
    {z : E} (hz : Germ P z) : Germ P (D z) := by
  exact localIdeal_top.mp (localIdeal_preserve hd
    (fun a _ => ⟨⟨_, ht a⟩, Submodule.mem_top, rfl⟩) (localIdeal_top.mpr hz))

def Regular (L : Y → Subalgebra K E) (D : E →+ E) : Prop :=
  ∀ y : Y, ∀ z ∈ L y, D z ∈ L y

/-- The operator is defined on every open, including opens spread over many charts. -/
def descend (hd : FLinear e D) (hr : Regular L D) : Operator L e where
  app U := {
    toFun s := ⟨fun x => D (s.val x), (sec_locally s).map D,
      fun x => hr _ _ (sec_mem s x)⟩
    map_zero' := sec_ext fun _ => map_zero D
    map_add' := fun _ _ => sec_ext fun _ => map_add D _ _ }
  natural _ _ := rfl
  linear _ := by
    intro a b
    apply sec_ext
    intro x
    change D ((a ^ (2 ^ e) : Sec L _).val x * b.val x) = a.val x * D (b.val x)
    rw [Subalgebra.coe_pow, Pi.pow_apply, hd]

theorem descend_apply (hd : FLinear e D) (hr : Regular L D) (s : Sec L U) (x : U) :
    ((descend hd hr).app U s).val x = D (s.val x) := rfl

namespace Operator
variable (σ : Operator L e)

def Normalized : Prop := ∀ U, σ.app U 1 = 1

theorem retraction (h : σ.Normalized) (s : Sec L U) : σ.app U (s ^ (2 ^ e)) = s := by
  simpa only [mul_one, h U] using σ.linear U s 1

theorem respects_germs (s : Sec L U) (t : Sec L V)
    {y : Y} (hy : y ∈ U) (hy' : y ∈ V) (he : s.val ⟨y, hy⟩ = t.val ⟨y, hy'⟩) :
    (σ.app U s).val ⟨y, hy⟩ = (σ.app V t).val ⟨y, hy'⟩ := by
  obtain ⟨W, hw, i, j, h⟩ := (germ_eq_iff s t hy hy').mp he
  apply (germ_eq_iff _ _ hy hy').mpr
  exact ⟨W, hw, i, j, by rw [σ.natural, σ.natural, h]⟩

/-- This also applies to a competing sheaf operator with no prescribed rational formula. -/
theorem clear_germ (c : Affine L T) (s : Sec L U) (p : PrimeSpectrum T) (hp : c.pt p ∈ U)
    {b a : T} (he : s.val ⟨c.pt p, hp⟩ * (b : E) = a) :
    (b : E) * (σ.app U s).val ⟨c.pt p, hp⟩ =
      (σ.app c.domain (c.coordEquiv (b ^ (2 ^ e - 1) * a))).val ⟨c.pt p, c.mem_domain p⟩ := by
  let i : U ⊓ c.domain ≤ U := inf_le_left
  let j : U ⊓ c.domain ≤ c.domain := inf_le_right
  let t := restrict j (c.coordEquiv b)
  have ht : (t ^ (2 ^ e) * restrict i s : Sec L (U ⊓ c.domain)).val
        ⟨c.pt p, hp, c.mem_domain p⟩ =
      (c.coordEquiv (b ^ (2 ^ e - 1) * a)).val ⟨c.pt p, c.mem_domain p⟩ := by
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Pi.mul_apply, Pi.pow_apply,
        c.coord_apply, Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact clear_power he e
  have h := σ.respects_germs _ _ _ _ ht
  rw [σ.linear, ← σ.natural] at h
  exact h

theorem unique_on_chart {τ : Operator L e} (c : Affine L T)
    (agree : ∀ a, σ.app c.domain (c.coordEquiv a) = τ.app c.domain (c.coordEquiv a))
    (s : Sec L U) (p : PrimeSpectrum T) (hp : c.pt p ∈ U) :
    (σ.app U s).val ⟨c.pt p, hp⟩ = (τ.app U s).val ⟨c.pt p, hp⟩ := by
  obtain ⟨b, a, hb, he⟩ := (c.localRing p _).mp (sec_mem s ⟨c.pt p, hp⟩)
  apply mul_left_cancel₀ (ne_zero_of_avoids hb)
  rw [σ.clear_germ c s p hp he, τ.clear_germ c s p hp he, agree]

/-- A covering family of affine maps determines the whole sheaf morphism. -/
theorem unique {τ : Operator L e} {ι : Type*} {T : ι → Subalgebra K E}
    (c : ∀ i, Affine L (T i)) (cover : ∀ y : Y, ∃ i, y ∈ (c i).domain)
    (agree : ∀ i a, σ.app (c i).domain ((c i).coordEquiv a) =
      τ.app (c i).domain ((c i).coordEquiv a)) : σ = τ := by
  have happ : σ.app = τ.app := by
    funext U
    apply AddMonoidHom.ext
    intro s
    apply sec_ext
    rintro ⟨y, hy⟩
    obtain ⟨i, p, rfl⟩ := cover y
    exact σ.unique_on_chart (c i) (agree i) s p hy
  cases σ
  cases τ
  congr

theorem glue {ι : Type*} (W : ι → Opens Y)
    (sub : ∀ i, W i ≤ U) (cover : ∀ x : U, ∃ i, x.val ∈ W i)
    (s : Sec L U) :
    ∃! t : Sec L U, ∀ i, restrict (sub i) t = σ.app (W i) (restrict (sub i) s) := by
  refine ⟨σ.app U s, fun i => σ.natural (sub i) s, fun t ht => ?_⟩
  exact sec_local_ext W sub cover fun i => (ht i).trans (σ.natural (sub i) s).symm

end Operator

theorem descend_normalized (hd : FLinear e D) (hr : Regular L D) (h1 : D 1 = 1) :
    (descend hd hr).Normalized := fun _ => sec_ext fun _ => h1

end
end Char2Atlas
