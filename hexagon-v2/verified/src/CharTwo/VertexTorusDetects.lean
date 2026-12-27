import CharTwo.VertexTorusSimple

/-!
# Detection of unipotent families by Borels through the torus

Pass down a composition series of the given regular action. On
each simple factor the whole normal closure acts trivially. The
normal closure is thus connected and unipotent, so its Zariski
closure vanishes by reductivity.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

open Symbol
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {r : ℕ}
    {π : Action K (G.Point K) V} {T : G.Torus r} {X : Set (G.Point K)}
    {W : Submodule K V}

def factorAction (h : Weights.Stable π W) : Action K (G.Point K) (V ⧸ W) where
  toFun g := W.mapQ W (π g) (fun _ => h g _)
  map_one' := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := W.mkQ_surjective y
    rw [Submodule.mkQ_apply,Submodule.mapQ_apply,map_one,one_apply_eq_self,one_apply_eq_self]
  map_mul' g k := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := W.mkQ_surjective y
    rw [Submodule.mkQ_apply,mul_apply_eq_comp,Submodule.mapQ_apply,Submodule.mapQ_apply,
      Submodule.mapQ_apply,map_mul,mul_apply_eq_comp]

theorem factor_mk (h : Weights.Stable π W) (g : G.Point K) (x : V) :
    factorAction h g (W.mkQ x) = W.mkQ (π g x) := rfl

theorem factor_regular (reg : Flag.RegularCoefficients π) (h : Weights.Stable π W) :
    Flag.RegularCoefficients (factorAction h) := by
  intro e y
  obtain ⟨x,rfl⟩ := W.mkQ_surjective y
  obtain ⟨a,ha⟩ := reg (e.comp W.mkQ) x
  exact ⟨a,ha⟩

theorem square_one [CharP K 2] (h : Weights.Stable π W) {g : G.Point K}
    (ha : h.restrict g = 1) (hb : factorAction h g = 1) : π (g^2) = 1 := by
  apply LinearMap.ext
  intro x
  have hx : π g x - x ∈ W := by
    rw [← Submodule.Quotient.eq]
    change W.mkQ _ = W.mkQ _
    rw [← factor_mk h,hb,one_apply_eq_self]
  have he : π g (π g x - x) = π g x - x :=
    congrArg Subtype.val (LinearMap.congr_fun ha ⟨_,hx⟩)
  rw [map_sub,sub_eq_sub_iff_add_eq_add,Vertex.twice (K := K)] at he
  rw [pow_two,map_mul,mul_apply_eq_comp,one_apply_eq_self]
  exact add_right_cancel (he.trans (Vertex.twice (K := K) x).symm)

theorem normal_connected (hc : G.Connected X) (h1 : 1 ∈ X) :
    G.Connected (Subgroup.normalClosure X : Set (G.Point K)) := by
  apply Hull.connected_generate
  intro g hg
  obtain ⟨x,hx,hxg⟩ := Group.mem_conjugatesOfSet_iff.mp hg
  obtain ⟨b,rfl⟩ := isConj_iff.mp hxg
  refine ⟨_,hc.image (conjugate b⁻¹),⟨1,h1,map_one _⟩,⟨x,hx,by simp only [conjugate_at,inv_inv]⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  simp only [conjugate_at,inv_inv]
  exact Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure hy) _

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

namespace Common
variable (h : T.Common X) (adj : T.Adjust)
include h adj

theorem normal_power [IsDomain A] [Module.Finite K V] {g : G.Point K}
    (hg : g ∈ Subgroup.normalClosure X) (reg : Flag.RegularCoefficients π)
    (n : ℕ) (hn : Module.finrank K V ≤ n) : π (g^(2^n : ℕ)) = 1 := by
  induction n generalizing V with
  | zero =>
    let := (Module.finrank_zero_iff (R := K) (M := V)).mp (Nat.eq_zero_of_le_zero hn)
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  | succ n ih =>
    cases subsingleton_or_nontrivial V with
    | inl hsub => exact LinearMap.ext fun _ => hsub.elim _ _
    | inr hnt =>
      obtain ⟨W,hw,hne,hs⟩ := simple_subaction π
      let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
      have hq : Module.finrank K (V ⧸ W) ≤ n := by
        have := W.finrank_quotient_add_finrank
        have : 0 < Module.finrank K W := Module.finrank_pos
        omega
      rw [pow_succ,pow_mul]
      exact square_one hw (h.normal_acts adj (reg.restrict hw) hs (Subgroup.pow_mem _ hg _))
        (ih (factor_regular reg hw) hq)

theorem normal_unipotent [IsDomain A] : G.Unipotent (Subgroup.normalClosure X) := by
  obtain ⟨W,π,hW,reg,hi⟩ := G.finite_faithful
  intro g hg
  exact ⟨Module.finrank K W,hi ((h.normal_power adj hg reg _ le_rfl).trans (map_one π).symm)⟩

theorem eq_one (red : G.Reductive) {g : G.Point K} (hg : g ∈ X) : g = 1 := by
  let := red.domain
  let H := Subgroup.normalClosure X
  have he := red.radical K (Hull.closure H) (Hull.normal H Subgroup.normalClosure_normal)
    (Hull.closed H) (Hull.connected H (normal_connected h.connected h.one))
    (Hull.unipotent H (h.normal_unipotent adj))
  have hm := Hull.le H (Subgroup.subset_normalClosure hg)
  rwa [he,Subgroup.mem_bot] at hm

end Common

theorem Adjust.detects (adj : T.Adjust) (red : G.Reductive) : T.Detects := by
  intro X hc h1 hp ha g hg
  exact (show T.Common X from ⟨hc,h1,hp,ha⟩).eq_one adj red hg

end CharTwo.AffineGroup.Torus
