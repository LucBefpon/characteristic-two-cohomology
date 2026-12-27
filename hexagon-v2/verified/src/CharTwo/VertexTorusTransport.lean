import CharTwo.VertexTorusPower
import CharTwo.VertexTorusCriteria
import CharTwo.SymbolTorusCentral

/-!
# Transport by the normalizer

To adjust a transporter between two lines fixed by one torus,
it suffices to conjugate two tori inside the identity component
of a line stabilizer. The same adjustment applies to Borel subgroups.
-/

noncomputable section
namespace CharTwo.AffineGroup

open Symbol
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {r : ℕ}
    {π : Action K (G.Point K) V}
    {B H : Subgroup (G.Point K)} {T : G.Torus r}

theorem Borel.transport (h : G.Borel B) (g : G.Point K) :
    G.Borel (B.comap (AffineGroup.conjugate g).point) := by
  refine ⟨h.1.conjugated _,fun C hc hle => le_antisymm ?_ hle⟩
  have he : C.comap (AffineGroup.conjugate g⁻¹).point = B := by
    apply h.2 _ (hc.conjugated _)
    intro x hx
    apply hle
    rw [Subgroup.mem_comap,conjugate_at,conjugate_at,inv_inv]
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hx
  intro x hx
  rw [Subgroup.mem_comap,← he,Subgroup.mem_comap,conjugate_at,conjugate_at,inv_inv]
  simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using hx

namespace Torus

theorem solvable_range [Infinite K] (T : G.Torus r) : G.SolvableConnected T.τ.range := by
  refine ⟨T.closed,T.connected_points,Group.isSolvable_of_comm ?_⟩
  rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
  apply Subtype.ext
  exact (map_mul T.τ u v).symm.trans ((congrArg T.τ (mul_comm u v)).trans (map_mul T.τ v u))

/-- Pull the torus across the inner automorphism with parameter g. -/
def moved (T : G.Torus r) (g : G.Point K) : G.Torus r := by
  let ψ : TorusPoints K r →* G.Point K := (conjugate g).point.comp T.τ
  have reg : LaurentFamily ψ := fun a => T.regular ((conjugate g).pull a)
  refine ofCoordinates ψ reg ?_
  intro i
  obtain ⟨a,ha⟩ := T.coordinates i
  refine ⟨(conjugate g⁻¹).pull a,fun u => ?_⟩
  rw [← Hom.point_eval,show ψ u = (conjugate g).point (T.τ u) from rfl,conjugate_at,
    conjugate_at,inv_inv]
  simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using ha u

theorem moved_apply (T : G.Torus r) (g : G.Point K) (u : TorusPoints K r) :
    (T.moved g).τ u = g⁻¹*T.τ u*g := conjugate_at _ _

theorem moved_mem (T : G.Torus r) (g t : G.Point K) :
    t ∈ T.τ.range ↔ g⁻¹*t*g ∈ (T.moved g).τ.range := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,T.moved_apply _ _⟩
  rintro ⟨v,hv⟩
  rw [moved_apply] at hv
  exact ⟨v,mul_left_cancel (mul_right_cancel hv)⟩

theorem moved_le (T : G.Torus r) (g : G.Point K)
    (h : ∀ t ∈ T.τ.range, g⁻¹*t*g ∈ H) : (T.moved g).τ.range ≤ H := by
  rintro _ ⟨u,rfl⟩
  rw [moved_apply]
  exact h _ ⟨u,rfl⟩

theorem moved_maximal (h : T.Maximal) (g : G.Point K) : (T.moved g).Maximal := by
  intro l S hS
  have he : (S.moved g⁻¹).τ.range = T.τ.range := by
    apply h
    intro t ht
    have hx := (S.moved_mem g⁻¹ _).mp (hS ((T.moved_mem g t).mp ht))
    simpa only [inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using hx
  apply le_antisymm _ hS
  intro t ht
  have hx := (S.moved_mem g⁻¹ t).mp ht
  rw [he,inv_inv] at hx
  have h' := (T.moved_mem g _).mp hx
  simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using h'

theorem MaximalIn.powerBound [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (h : T.MaximalIn H) (sep : G.separating) (hc : G.Closed (H : Set (G.Point K))) :
    T.PowerBound H := by
  obtain ⟨m,hm,hp⟩ := h.power sep hc
  exact ⟨m,hm,fun c h => hp c (T.central_le _ h) (T.central_commutes _ h)⟩

theorem maximalIn (h : T.Maximal) (hle : T.τ.range ≤ H) : T.MaximalIn H :=
  ⟨hle,fun S hS _ => h S hS⟩

def Adjust (T : G.Torus r) : Prop :=
  ∀ B : Subgroup (G.Point K), G.Closed (B : Set (G.Point K)) → T.τ.range ≤ B →
    ∀ g : G.Point K, (∀ t ∈ T.τ.range, g⁻¹*t*g ∈ B) →
      ∃ h ∈ B, g*h ∈ Subgroup.normalizer (T.τ.range : Set (G.Point K))

theorem Adjust.borel [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]
    (adj : T.Adjust) : T.BorelConjugacy := by
  intro B C hb hc hB hC
  obtain ⟨g,hg⟩ := hb.conjugate hc
  obtain ⟨h,hh,hn⟩ := adj _ hc.1.1 hC g (fun t ht => (hg t).mp (hB ht))
  refine ⟨g*h,Subgroup.mem_normalizer_iff''.mp hn,fun b => ?_⟩
  have hm : h ∈ Subgroup.normalizer (C : Set (G.Point K)) := Subgroup.le_normalizer hh
  rw [hg,Subgroup.mem_normalizer_iff''.mp hm _,mul_inv_rev]
  simp only [mul_assoc]

theorem Adjust.line (adj : T.Adjust) (reg : Flag.RegularCoefficients π) {x y : V}
    (hx : T.τ.range ≤ Projective.line π x) (hy : T.τ.range ≤ Projective.line π y)
    (hxn : x ≠ 0) (hyn : y ≠ 0) (hor : InOrbit π x y) :
    ∃ n ∈ Subgroup.normalizer (T.τ.range : Set (G.Point K)), ∃ c : K, y = c • π n x := by
  obtain ⟨g,c,hg⟩ := hor
  obtain ⟨h,hh,hn⟩ := adj _ (reg.line_closed hxn) hx g fun t ht =>
    (Projective.line_conjugate hyn hg t).mp (hy ht)
  obtain ⟨d,hd⟩ := hh
  have hm : d ≠ 0 := fun he => action_nonzero _ hxn h (hd.trans (by rw [he,zero_smul]))
  exact ⟨g*h,hn,c/d,by rw [map_mul,mul_apply_eq_comp,hd,map_smul,smul_smul,div_mul_cancel₀ _ hm,hg]⟩

end Torus
end CharTwo.AffineGroup
