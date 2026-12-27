import PhaseTwo.OrbitFieldMarkedPairInduction
import AstraSprint.ZeroT

/-! # Recovering the standard subset from the parabolic Lie algebra -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [Infinite K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open PhaseTwo.OrbitFieldMarkedPair

/-- Closure under each reflection for which both root lines occur. -/
def stable (d : F.Data) (S : F.P → Prop) : Prop :=
  ∀ a ∈ d.roots, S a → ∀ b ∈ d.signedRoots, S b → S (d.rootReflection a b)

def simples (d : F.Data) (S : F.P → Prop) : Finset F.P := by
  classical
  exact (simpleRoots d.roots).filter S

variable {S : F.P → Prop} (hs : d.RootSupport) (hd : d.NoDouble)
    (neg : ∀ a ∈ d.roots, S (-a)) (h : stable d S)

include hs hd in
/-- A positive root and a simple root making an acute angle. Reflection
in the first root carries the second to the negative chamber. -/
theorem opposite (ha : a ∈ d.roots) (hb : b ∈ simpleRoots d.roots)
    (hp : 0 < pair a (d.coroot b)) : -(d.rootReflection a b) ∈ d.roots := by
  have hb' := (mem_simpleRoots.mp hb).1
  by_cases he : b = a
  · subst b
    rwa [d.reflection_neg _ ha,neg_neg]
  have hl := hs.positive _ (hs.simple_reflects hd hb ha he)
  have hpos := mul_pos hp (hs.positive _ hb')
  have hq := (d.pair_positive_iff ha hb').mp hp
  apply (hs.signed _ ha _ hb').resolve_left
  intro hu
  have hh := hs.positive _ hu
  have hh' := hs.height_simple hd hb
  unfold height at *
  rw [reflection_apply,sub_pair,smul_pair] at hl hh
  have ht := mul_le_mul_of_nonneg_left (show 1 ≤ pair a (d.coroot b) by omega)
    (hs.positive _ hb').le
  have hu' := mul_le_mul_of_nonneg_right (show 1 ≤ pair b (d.coroot a) by omega)
    (hs.positive _ ha).le
  unfold height at ht hu'
  omega

include hs hd neg h in
theorem support_subset (ha : a ∈ d.roots) (hm : S a) : a ∈ subsystem d (simples d S) := by
  classical
  have hJ : simples d S ⊆ simpleRoots d.roots := Finset.filter_subset _ _
  have aux (n : ℕ) (a : F.P) (ha : a ∈ d.roots) (hm : S a) (hn : d.height a ≤ n) :
      a ∈ subsystem d (simples d S) := by
    induction n generalizing a with
    | zero => have := hs.positive _ ha; omega
    | succ n ih =>
      by_cases he : a ∈ simpleRoots d.roots
      · exact mem_subsystem.mpr ⟨ha,AddSubmonoid.subset_closure
          (show a ∈ simples d S from Finset.mem_filter.mpr ⟨he,hm⟩)⟩
      obtain ⟨b,hb,hp⟩ := positive_simple hs.subsystem hs.positive ha
      have hb' := (mem_simpleRoots.mp hb).1
      have hbS : S b := by
        have hneg := opposite hs hd ha hb hp
        have hh := h a ha hm (d.rootReflection a b) ((d.mem_signedRoots _).mpr (.inr hneg))
          (by simpa only [neg_neg] using neg _ hneg)
        rwa [show d.rootReflection a (d.rootReflection a b) = b from
          DFunLike.congr_fun (d.reflection_involution a ha) b] at hh
      have hc := hs.simple_reflects hd hb ha (by rintro rfl; contradiction)
      have hms := h b hb' hbS a ((d.mem_signedRoots _).mpr (.inl ha)) hm
      have hc' : d.height (d.rootReflection b a) ≤ n := by
        have hh := mul_pos hp (hs.positive _ hb')
        unfold height at *
        rw [reflection_apply,sub_pair,smul_pair]
        omega
      have hsub := ih _ hc hms hc'
      have hbJ : b ∈ simples d S := Finset.mem_filter.mpr ⟨hb,hbS⟩
      have hbs := (mem_subsystem (d := d) (J := simples d S)).mpr
        ⟨hb',AddSubmonoid.subset_closure hbJ⟩
      have heq : d.rootReflection b (d.rootReflection b a) = a :=
        DFunLike.congr_fun (d.reflection_involution b hb') a
      have hsys := (subsystem_is_subsystem hs hJ).1
      have hh := hsys.signed _ hbs _ hsub
      rw [heq] at hh
      exact hh.resolve_right fun hn => hs.signed.asymmetric ha (hsys.sub hn)
  exact aux (d.height a).toNat a ha hm (by omega)

include hs hd h in
theorem subset_support (ha : a ∈ subsystem d (simples d S)) : S a := by
  classical
  obtain ⟨s,he⟩ := subsystem_is_subsystem hs
    (show simples d S ⊆ simpleRoots d.roots from Finset.filter_subset _ _)
  refine propagate s hs hd (fun a _ => S a) ?_ ?_ a ha
  · intro b hb
    rw [he] at hb
    exact (Finset.mem_filter.mp hb).2
  intro b hb c hc _ h₁ h₂
  exact h b (s.sub hb) h₁ c ((d.mem_signedRoots _).mpr (.inl (s.sub hc))) h₂

end
end PhaseTwo.Manuscript.Parabolic
