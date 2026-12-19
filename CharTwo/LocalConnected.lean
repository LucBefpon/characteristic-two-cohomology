import CharTwo.SymbolRegular
import CharTwo.Reductive
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Irreducibility of connected subgroups

We use only the point-set definition of connectedness. An ascending
chain argument gives a nonempty irreducible principal open. Translation
supplies one through every point. For any regular function its support
is then both open and closed on the subgroup.
-/

namespace CharTwo.AffineGroup.SubgroupVariety
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

def vanish (Y : Set (G.Point K)) : Ideal A := ⨅ p ∈ Y, RingHom.ker p.eval

theorem mem_vanish (Y : Set (G.Point K)) (b : A) :
    b ∈ vanish Y ↔ ∀ p ∈ Y, p.eval b = 0 := by
  simp only [vanish,Ideal.mem_iInf,RingHom.mem_ker]

def patch (Y : Set (G.Point K)) (b : A) : Set (G.Point K) :=
  {p | p ∈ Y ∧ p.eval b ≠ 0}

def zeros (G : AffineGroup K A) (I : Set A) : Set (G.Point K) :=
  {p | ∀ a ∈ I, p.eval a = 0}

theorem closed_zeros (I : Set A) : G.Closed (zeros G I) := by
  intro p hp
  change ¬∀ a ∈ I, p.eval a = 0 at hp
  push Not at hp
  obtain ⟨a,ha,hn⟩ := hp
  exact ⟨fun y => y.eval a, ⟨1,fun _ => a,fun _ => 1,fun y => by simp⟩,
    hn,fun _ h => h a ha⟩

theorem proper {Y : Set (G.Point K)} (h : Y.Nonempty) : vanish Y ≠ ⊤ := by
  obtain ⟨p,hp⟩ := h
  intro he
  have h1 := (mem_vanish Y 1).mp (by rw [he]; exact Submodule.mem_top) _ hp
  exact one_ne_zero ((map_one p.eval).symm.trans h1)

variable [IsNoetherianRing A]

theorem irreducible_patch {Y : Set (G.Point K)} (h : Y.Nonempty) :
    ∃ b, (patch Y b).Nonempty ∧ (vanish (patch Y b)).IsPrime := by
  let S := {I : Ideal A | ∃ b, (patch Y b).Nonempty ∧ I = vanish (patch Y b)}
  have hn : S.Nonempty := by
    obtain ⟨p,hp⟩ := h
    exact ⟨_,1,⟨p,hp,by rw [map_one]; exact one_ne_zero⟩,rfl⟩
  let : WellFoundedGT (Ideal A) := IsNoetherian.wf (inferInstance : IsNoetherian A A)
  obtain ⟨_,⟨b,hb,rfl⟩,hm⟩ := wellFounded_gt.has_min S hn
  refine ⟨b,hb,proper hb,fun {x y} hxy => ?_⟩
  by_cases hx : x ∈ vanish (patch Y b)
  · exact Or.inl hx
  rw [mem_vanish] at hx
  push Not at hx
  obtain ⟨p,⟨hp,hbp⟩,hxp⟩ := hx
  have hp' : (patch Y (b*x)).Nonempty := ⟨p,hp,by rw [map_mul]; exact mul_ne_zero hbp hxp⟩
  have hle : vanish (patch Y b) ≤ vanish (patch Y (b*x)) := by
    intro a ha
    apply (mem_vanish _ _).mpr
    rintro q ⟨hq,hn⟩
    rw [map_mul] at hn
    exact (mem_vanish _ _).mp ha q ⟨hq,left_ne_zero_of_mul hn⟩
  have he : vanish (patch Y b) = vanish (patch Y (b*x)) :=
    eq_of_le_of_not_lt hle (hm _ ⟨_,hp',rfl⟩)
  right
  rw [he,mem_vanish]
  rintro q ⟨hq,hn⟩
  rw [map_mul] at hn
  have hz := (mem_vanish _ _).mp hxy q ⟨hq,left_ne_zero_of_mul hn⟩
  rw [map_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (right_ne_zero_of_mul hn)

variable (B : Subgroup (G.Point K))

omit [IsNoetherianRing A] in
theorem translate {g : G.Point K} (hg : g ∈ B) (b a : A) :
    a ∈ vanish (patch (B : Set (G.Point K)) (G.regularL g b)) ↔
    G.regularL g⁻¹ a ∈ vanish (patch (B : Set (G.Point K)) b) := by
  rw [mem_vanish,mem_vanish]
  have he (x : G.Point K) (g : G.Point K) (c : A) :
      x.eval (G.regularL g c) = (g⁻¹*x).eval c := G.regular_left c g x
  constructor
  · rintro h p ⟨hp,hb⟩
    rw [he,inv_inv]
    exact h _ ⟨B.mul_mem hg hp,by rwa [he,inv_mul_cancel_left]⟩
  · rintro h p ⟨hp,hb⟩
    rw [he] at hb
    have hz := h _ ⟨B.mul_mem (B.inv_mem hg) hp,hb⟩
    rwa [he,inv_inv,mul_inv_cancel_left] at hz

theorem patch_at (p : G.Point K) (hp : p ∈ B) :
    ∃ b, p.eval b ≠ 0 ∧ (vanish (patch (B : Set (G.Point K)) b)).IsPrime := by
  obtain ⟨b,⟨q,hq,hb⟩,hir⟩ := irreducible_patch (Y := (B : Set (G.Point K))) ⟨p,hp⟩
  let g := p*q⁻¹
  have hg : g ∈ B := B.mul_mem hp (B.inv_mem hq)
  have he : p.eval (G.regularL g b) ≠ 0 := by
    rw [show p.eval (G.regularL g b) = (g⁻¹*p).eval b from G.regular_left b g p,
      show g⁻¹*p = q by simp [g,mul_assoc]]
    exact hb
  refine ⟨_,he,proper ⟨p,hp,he⟩,fun {x y} hxy => ?_⟩
  have hm := (translate B hg b _).mp hxy
  rw [G.regularL_apply,map_mul] at hm
  exact (hir.mem_or_mem hm).imp ((translate B hg b x).mpr) ((translate B hg b y).mpr)

theorem prime (h : G.Connected (B : Set (G.Point K))) :
    (vanish (B : Set (G.Point K))).IsPrime := by
  let Y := (B : Set (G.Point K))
  refine ⟨proper h.1,fun {f g} hfg => ?_⟩
  let J := vanish (patch Y f)
  let U := zeros G (J : Set A)
  let V := zeros G {b : A | patch Y b ⊆ U}
  have cover : Y ⊆ U ∪ V := by
    intro p hp
    by_cases hu : p ∈ U
    · exact Or.inl hu
    exact Or.inr (fun b hb => by_contra fun hn => hu (hb ⟨hp,hn⟩))
  have disj : Y ∩ U ∩ V = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro p ⟨⟨hp,hu⟩,hv⟩
    obtain ⟨b,hn,hb⟩ := patch_at B p hp
    have hf : f ∉ vanish (patch Y b) := by
      intro hz
      apply hn
      apply hu b
      apply (mem_vanish _ _).mpr
      rintro q ⟨hq,he⟩
      exact by_contra fun hq' => he ((mem_vanish _ _).mp hz q ⟨hq,hq'⟩)
    apply hn
    apply hv b
    intro q hq a ha
    have hm : f*a ∈ vanish (patch Y b) := by
      apply (mem_vanish _ _).mpr
      rintro r ⟨hr,_⟩
      rw [map_mul]
      by_cases hz : r.eval f = 0
      · rw [hz,zero_mul]
      rw [(mem_vanish _ _).mp ha r ⟨hr,hz⟩,mul_zero]
    exact (mem_vanish _ _).mp ((hb.mem_or_mem hm).resolve_left hf) q hq
  rcases h.2 U V (closed_zeros _) (closed_zeros _) cover disj with hu | hv
  · right
    apply (mem_vanish _ _).mpr
    intro p hp
    apply hu hp g
    apply (mem_vanish _ _).mpr
    rintro q ⟨hq,hn⟩
    have he := (mem_vanish _ _).mp hfg q hq
    rw [map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hn
  · left
    apply (mem_vanish _ _).mpr
    intro p hp
    exact hv hp f (fun q hq a ha => (mem_vanish _ _).mp ha q hq)

end
end CharTwo.AffineGroup.SubgroupVariety
