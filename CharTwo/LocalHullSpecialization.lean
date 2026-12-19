import CharTwo.LocalTorusConnected

/-!
# Specializations of a connected set of geometric points

All rational points satisfying the algebraic relations of a given
extension point are its specializations. The full set of such points
for a connected family is connected. This transfers connectedness
without a choice of model for the extension of the group.
-/
namespace CharTwo.AffineGroup.Hull
noncomputable section
set_option autoImplicit false
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {x : G.Point K} {u : G.Point L} {S : Set (G.Point L)}
    {V : Set (G.Point K)}

def Specializes (u : G.Point L) (x : G.Point K) : Prop := RingHom.ker u.eval ≤ RingHom.ker x.eval

def specializations (S : Set (G.Point L)) : Set (G.Point K) :=
  {x | ∃ u ∈ S, Specializes u x}

def expand (V : Set (G.Point K)) (L : Type) [Field L] [Algebra K L] : Set (G.Point L) :=
  {u | ∀ a, (∀ x ∈ V, x.eval a = 0) → u.eval a = 0}

theorem expand_closed (V : Set (G.Point K)) : G.Closed (expand V L) := by
  intro u h
  change ¬ ∀ a, (∀ x ∈ V, x.eval a = 0) → u.eval a = 0 at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  exact ⟨fun z => z.eval a,⟨1,fun _ => a,fun _ => 1,fun z => by simp⟩,hn,fun _ hy => hy a ha⟩

theorem Specializes.mem (h : Specializes u x) (hv : G.Closed V) (hu : u ∈ expand V L) : x ∈ V :=
  hv.test fun a ha => h (hu a ha)

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem test_specializations (u : G.Point L) (a : A)
    (he : ∀ x : G.Point K, Specializes u x → x.eval a = 0) : u.eval a = 0 := by
  obtain ⟨n,hn⟩ := (Vertex.vanishes_iff_radical K (RingHom.ker u.eval) a).mp
    (fun f hf => he ⟨f⟩ hf)
  exact IsNilpotent.eq_zero ⟨n,by rw [← map_pow];exact hn⟩

theorem exists_specialization (u : G.Point L) : ∃ x, Specializes u x := by
  by_contra! h
  have he := test_specializations u 1 fun x hx => (h x hx).elim
  exact one_ne_zero ((map_one u.eval).symm.trans he)

theorem specialize_connected (hc : G.Connected S) : G.Connected (specializations S) := by
  obtain ⟨u,hu⟩ := hc.1
  obtain ⟨x,hx⟩ := exists_specialization u
  refine ⟨⟨x,_,hu,hx⟩,?_⟩
  intro U V hu hv h₁ h₂
  have he : S ⊆ expand U L ∪ expand V L := by
    intro u ha
    by_contra h
    change ¬ ((∀ a, (∀ x ∈ U, x.eval a = 0) → u.eval a = 0) ∨
      ∀ b, (∀ x ∈ V, x.eval b = 0) → u.eval b = 0) at h
    push Not at h
    obtain ⟨⟨a,ha',hn⟩,⟨b,hb,hm⟩⟩ := h
    apply mul_ne_zero hn hm
    rw [← map_mul]
    apply test_specializations
    intro x hx
    rw [map_mul]
    rcases h₁ ⟨u,ha,hx⟩ with h|h
    · rw [ha' _ h,zero_mul]
    · rw [hb _ h,mul_zero]
  have hd : S ∩ expand U L ∩ expand V L = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro u ⟨⟨hu',hU⟩,hV⟩
    obtain ⟨x,hx⟩ := exists_specialization u
    have hm : x ∈ specializations S ∩ U ∩ V := ⟨⟨⟨u,hu',hx⟩,hx.mem hu hU⟩,hx.mem hv hV⟩
    exact Set.notMem_empty _ (h₂ ▸ hm)
  rcases hc.2 _ _ (expand_closed U) (expand_closed V) he hd with he|he
  · left
    rintro x ⟨u,h,hx⟩
    exact hx.mem hu (he h)
  right
  rintro x ⟨u,h,hx⟩
  exact hx.mem hv (he h)

end
end CharTwo.AffineGroup.Hull
