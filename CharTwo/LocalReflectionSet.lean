import CharTwo.LocalShort

/-!
# Orthogonal reflections and the size of a perpendicular cascade

A dominant root may replace a highest root in the sign calculation.
The other factors are the cascade in its perpendicular subsystem.
Products of orthogonal integral reflections are implemented by actual
normalizer elements, including when the roots are not strongly orthogonal.
-/

namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {a b : F.P} {C : Finset F.P}

def actionSet (d : F.Data) (C : Finset F.P) : Module.End ℤ F.P where
  toFun := d.reflectSum C
  map_add' x y := by
    simp only [reflectSum,add_pair,add_smul,Finset.sum_add_distrib,add_sub_add_comm]
  map_smul' n x := by
    simp only [reflectSum,smul_pair,mul_smul,RingHom.id_apply,smul_sub,Finset.smul_sum]

theorem actionSet_apply (d : F.Data) (C : Finset F.P) (x : F.P) :
    d.actionSet C x = d.reflectSum C x := rfl

structure OrthogonalSet (d : F.Data) (C : Finset F.P) : Prop where
  sub : C ⊆ d.roots
  perp : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Lattice.pair a (d.coroot b) = 0

namespace OrthogonalSet
variable (h : d.OrthogonalSet C)
include h

theorem subset {D : Finset F.P} (hs : D ⊆ C) : d.OrthogonalSet D :=
  ⟨hs.trans h.sub,fun a ha b hb => h.perp a (hs ha) b (hs hb)⟩

theorem normalizes : d.actionSet C ∈ F.normalizerMaps := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    have he : d.actionSet ∅ = 1 := by
      apply LinearMap.ext
      intro x
      rw [actionSet_apply,reflectSum,Finset.sum_empty,sub_zero]
      rfl
    rw [he]
    exact F.normalizerMaps.one_mem
  | @insert a C hn ih =>
    have hs : C ⊆ insert a C := Finset.subset_insert _ _
    have ha := Finset.mem_insert_self a C
    have hp (b : F.P) (hb : b ∈ C) := h.perp b (hs hb) a ha (fun e => hn (e ▸ hb))
    have he : d.actionSet (insert a C) = d.rootReflection a * d.actionSet C :=
      LinearMap.ext fun x => (step_degree (h.sub ha) hp x).1
    rw [he]
    exact F.normalizerMaps.mul_mem (d.reflection_normalizes _ (h.sub ha)) (ih (h.subset hs))

theorem degree (ha : a ∈ C) (x : F.P) :
    Lattice.pair (d.actionSet C x) (d.coroot a) = -Lattice.pair x (d.coroot a) := by
  rw [actionSet_apply,reflectSum,sub_pair,sum_pair,Finset.sum_eq_single_of_mem a ha]
  · rw [smul_pair,(d.reflection _ (h.sub ha)).1]
    omega
  intro b hb hn
  rw [smul_pair,h.perp b hb a ha hn,mul_zero]

theorem involution : Function.Involutive (d.actionSet C) := by
  intro x
  have he : ∑ b ∈ C, Lattice.pair (d.actionSet C x) (d.coroot b) • b =
      -(∑ b ∈ C, Lattice.pair x (d.coroot b) • b) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b hb => by rw [h.degree hb,neg_smul]
  rw [actionSet_apply,reflectSum,he,actionSet_apply,reflectSum,sub_neg_eq_add,sub_add_cancel]

end OrthogonalSet

namespace DominantRoot
variable [Infinite K] (g : d.DominantRoot a)
    (hc : Cascade d.coroot (d.perp d.roots a) C)
include g hc

theorem perpendicular_set : d.OrthogonalSet (insert a C) := by
  have hu : d.perp d.roots a ⊆ d.roots := Finset.filter_subset _ _
  have hs := hc.subset.trans hu
  have hp (b : F.P) (hb : b ∈ C) := (Finset.mem_filter.mp (hc.subset hb)).2
  refine ⟨Finset.insert_subset g.root hs,?_⟩
  intro b hb c h' hn
  rcases Finset.mem_insert.mp hb with rfl|hbC
  · have he := (Finset.mem_insert.mp h').resolve_left hn.symm
    exact (d.pair_zero_iff g.root (hs he)).mpr (hp _ he)
  rcases Finset.mem_insert.mp h' with rfl|h'
  · exact hp _ hbC
  exact d.perpendicular hc hu hbC h' hn

theorem perpendicular_negative (hb : b ∈ d.roots) :
    -d.actionSet (insert a C) b ∈ d.roots := by
  have h := g.support.signed
  have hu : d.perp d.roots a ⊆ d.roots := Finset.filter_subset _ _
  have hp (c : F.P) (hc' : c ∈ C) := (Finset.mem_filter.mp (hc.subset hc')).2
  have hn : a ∉ C := fun e => by have := hp a e;rw [g.two] at this;contradiction
  rw [actionSet_apply]
  by_cases he : Lattice.pair b (d.coroot a) = 0
  · have hz : d.reflectSum (insert a C) b = d.reflectSum C b := by
      rw [reflectSum,Finset.sum_insert hn,he,zero_smul,zero_add]
      rfl
    rw [hz]
    exact hu ((h.perp a).reflectSum_negative hu hc (Finset.mem_filter.mpr ⟨hb,he⟩))
  have hs := (d.mem_signedRoots _).mpr (h.reflectSum (Finset.Subset.refl _) hc hu hb)
  rw [(step_degree g.root hp b).1]
  apply g.from_signed (signed_neg (h.reflect g.root hs))
  have hf := (step_degree g.root hp b).2
  rw [(step_degree g.root hp b).1] at hf
  rw [neg_pair,hf]
  have := g.nonneg hb
  omega

end DominantRoot
end
end CharTwo.AffineGroup.Flag.Data
