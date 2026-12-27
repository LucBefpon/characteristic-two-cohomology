import CharTwo.VertexTorusRelations

/-!
# Finite Laurent supports and interpolation on subgroups

On restriction to an arbitrary subgroup, only relations between
characters already in the finite support can affect a polynomial
identity. The argument works even if the subgroup is finite.
-/

noncomputable section
namespace CharTwo.Lattice.Diagonal

set_option autoImplicit false
variable {K : Type} [Field K] {r : ℕ}
    {S T : Finset (Lattice r)} {f g : TorusPoints K r → K}

def mon (K : Type) [Field K] (a : Lattice r) (t : TorusPoints K r) : K := character a t

def band (K : Type) [Field K] (S : Finset (Lattice r)) : Submodule K (TorusPoints K r → K) :=
  Submodule.span K (Set.range fun a : S => mon K a.val)

theorem mon_mem {a : Lattice r} (ha : a ∈ S) : mon K a ∈ band K S :=
  Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩

theorem band_mono (K : Type) [Field K] (h : S ⊆ T) : band K S ≤ band K T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact mon_mem (h a.property)

theorem constant_mem (c : K) : (fun _ : TorusPoints K r => c) ∈ band K {0} := by
  have h : (fun _ : TorusPoints K r => c) = c • mon K 0 := by
    funext t
    rw [Pi.smul_apply,smul_eq_mul,mon,character_zero,Units.val_one,mul_one]
  rw [h]
  exact (band K _).smul_mem _ (mon_mem (Finset.mem_singleton_self _))

theorem band_mul (hf : f ∈ band K S) (hg : g ∈ band K T) :
    f*g ∈ band K (Finset.image₂ (·+·) S T) := by
  unfold band at hf hg
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    have he : mon K a.val * mon K b.val = mon K (a.val+b.val) := by
      funext t
      rw [Pi.mul_apply,mon,mon,mon,character_add,Units.val_mul]
    rw [he]
    exact mon_mem (Finset.mem_image₂.mpr ⟨_,a.property,_,b.property,rfl⟩)
  | zero_left y _ => rw [zero_mul];exact Submodule.zero_mem _
  | zero_right x _ => rw [mul_zero];exact Submodule.zero_mem _
  | add_left _ _ _ _ _ _ ih ik => rw [add_mul];exact Submodule.add_mem _ ih ik
  | add_right _ _ _ _ _ _ ih ik => rw [mul_add];exact Submodule.add_mem _ ih ik
  | smul_left _ _ _ _ _ ih => rw [smul_mul_assoc];exact Submodule.smul_mem _ _ ih
  | smul_right _ _ _ _ _ ih => rw [mul_smul_comm];exact Submodule.smul_mem _ _ ih

theorem band_expansion (hf : f ∈ band K S) :
    ∃ c : Lattice r → K, ∀ x, f x = ∑ a ∈ S, c a * (character a x : K) := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hf
  refine ⟨fun a => if ha : a ∈ S then c ⟨a,ha⟩ else 0,fun x => ?_⟩
  rw [← hc,Finset.sum_apply]
  conv_rhs => rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [dite_eq_left a.property]
  rfl

theorem polynomial_band {ι : Type} (E : Finset (Lattice r)) (p : MvPolynomial ι K) :
    ∃ S : Finset (Lattice r), ∀ y : ι → TorusPoints K r → K, (∀ i, y i ∈ band K E) →
      (fun z => MvPolynomial.aeval (fun i => y i z) p) ∈ band K S := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨{0},fun y _ => ?_⟩
    simp only [MvPolynomial.aeval_C,Algebra.algebraMap_self_apply]
    exact constant_mem _
  | add p q ih ik =>
    obtain ⟨S,hS⟩ := ih
    obtain ⟨T,hT⟩ := ik
    refine ⟨S ∪ T,fun y hy => ?_⟩
    simp only [map_add]
    exact Submodule.add_mem _ (band_mono K Finset.subset_union_left (hS y hy))
      (band_mono K Finset.subset_union_right (hT y hy))
  | mul_X p i ih =>
    obtain ⟨S,hS⟩ := ih
    refine ⟨Finset.image₂ (·+·) S E,fun y hy => ?_⟩
    simp only [map_mul,MvPolynomial.aeval_X]
    exact band_mul (hS y hy) (hy i)

theorem interpolate (D : Subgroup (TorusPoints K r)) (S : Finset (Lattice r))
    (c : Lattice r → K) (x : TorusPoints K r)
    (h : ∀ t ∈ D, ∑ a ∈ S, c a * (character a t : K) = 0)
    (hx : ∀ i ∈ S, ∀ j ∈ S, (∀ t ∈ D, character i t = character j t) →
      character i x = character j x) :
    ∑ a ∈ S, c a * (character a x : K) = 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    by_cases hn : ∃ i ∈ S, ∃ j ∈ S, ∃ t ∈ D, character i t ≠ character j t
    · obtain ⟨i,hi,j,hj,t,ht,he⟩ := hn
      have step (b : Lattice r) (hb : b ∈ S) :
          (∑ a ∈ S, c a * (character a (t*x) : K)) =
          (character b t : K) * (∑ a ∈ S, c a * (character a x : K)) := by
        let d (a : Lattice r) := ((character a t : K) - (character b t : K)) * c a
        have eq (z : TorusPoints K r) :
            (∑ a ∈ S.erase b, d a * (character a z : K)) =
            (∑ a ∈ S, c a * (character a (t*z) : K)) -
              (character b t : K) * (∑ a ∈ S, c a * (character a z : K)) := by
          have hz : d b * (character b z : K) = 0 := by simp [d]
          conv_lhs => rw [← add_zero (∑ a ∈ S.erase b, d a * (character a z : K)),← hz,
            Finset.sum_erase_add _ _ hb]
          rw [Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by
            rw [character_mul,Units.val_mul]
            unfold d
            ring
        rw [← sub_eq_zero,← eq]
        apply ih _ (Finset.erase_ssubset hb) d
        · intro z hz
          rw [eq,h _ (D.mul_mem ht hz),h _ hz,mul_zero,sub_self]
        exact fun a ha b hb => hx a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      have e := (step i hi).symm.trans (step j hj)
      rw [← sub_eq_zero,← sub_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr fun h => he (Units.ext h))
    push Not at hn
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact Finset.sum_empty
    obtain ⟨i,hi⟩ := hs
    have hc := h _ D.one_mem
    simp only [character_one,Units.val_one,mul_one] at hc
    calc
      _ = ∑ a ∈ S, c a * (character i x : K) :=
        Finset.sum_congr rfl fun a ha => by rw [hx a ha i hi (hn a ha i hi)]
      _ = 0 := by rw [← Finset.sum_mul,hc,zero_mul]

open Classical
def shortRelations (D : Subgroup (TorusPoints K r)) (E : Finset (Lattice r)) :=
  (Finset.image₂ (·-·) E E).filter fun a => ∀ t ∈ D, character a t = 1

theorem solves_short {D : Subgroup (TorusPoints K r)} {x : TorusPoints K r} (hx : x ∈ D)
    (E : Finset (Lattice r)) : Solutions (shortRelations D E) x :=
  fun _ ha => (Finset.mem_filter.mp ha).2 x hx

theorem vanish_short {D : Subgroup (TorusPoints K r)} {x : TorusPoints K r}
    (hf : f ∈ band K S) (h : ∀ t ∈ D, f t = 0) (hx : Solutions (shortRelations D S) x) :
    f x = 0 := by
  obtain ⟨c,hc⟩ := band_expansion hf
  rw [hc]
  apply interpolate D _ c _ (fun t ht => (hc t).symm.trans (h t ht))
  intro i hi j hj he
  have eq (t : TorusPoints K r) : character (i-j) t = 1 ↔ character i t = character j t := by
    rw [sub_eq_add_neg,character_add,character_neg,mul_inv_eq_one]
  apply (eq _).mp
  exact hx _ (Finset.mem_filter.mpr ⟨Finset.mem_image₂.mpr ⟨i,hi,j,hj,rfl⟩,
    fun t ht => (eq _).mpr (he t ht)⟩)

end CharTwo.Lattice.Diagonal
