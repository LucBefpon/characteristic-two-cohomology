import CharTwo.SymbolBiOrderHighest

/-!
# Which summands of a height row occur above an order cutoff?

A nonzero coefficient at label i detects the i-weight projection of a
translate. At that height the projection is already a highest vector.
This argument works for every height isomorphism on the Tate side.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction B}

namespace HeightIso
variable [Infinite K] (e : d.HeightIso X)

theorem projected_nonzero {m : ℤ} {i : d.Λ} {x : d.W X.rep m}
    (hn : (e.readAt m i x).val 1 ≠ 0) :
    (d.split X.rep).proj i.val x.val ≠ 0 := by
  let s := d.split X.rep
  let v (a : F.P) : d.W X.rep m := ⟨s.proj a x.val,d.proj_W X x.property a⟩
  let f : d.W X.rep m →ₗ[K] K := (LinearMap.proj (1 : G.Point K)).comp
    ((d.nabla i.val).subtype.comp (e.readAt m i))
  have hsum : ∑ a ∈ s.support x.val, v a = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact s.sum_proj x.val
  intro he
  apply hn
  change f x = 0
  rw [← hsum,map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a = i.val
  · rw [ha,show v i.val = 0 from Subtype.ext he,map_zero]
  · by_contra h
    exact ha (section_at_identity (e.readAt_eigen (x := v a) (s.weight_proj a x.val) i) h)

theorem readAt_detects {m : ℤ} {i : d.Λ} {x : d.W X.rep m}
    (hn : e.readAt m i x ≠ 0) :
    ∃ g : G.Point K, (d.split X.rep).proj i.val (X.act g x.val) ≠ 0 := by
  obtain ⟨y,hy⟩ : ∃ y, (e.readAt m i x).val y ≠ 0 := by
    by_contra! h
    exact hn (Subtype.ext (funext h))
  refine ⟨y⁻¹,e.projected_nonzero (x := ⟨_,d.W_act X x.property y⁻¹⟩) (i := i) ?_⟩
  rw [e.readAt_action,inducedAct_apply,inv_inv,mul_one]
  exact hy

end HeightIso

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] (h : G.Reductive)

theorem HeightIso.order_bound (e : d.HeightIso (G.tateUntwist h.smooth))
    {m : ℤ} {q : ℕ} {i : d.Λ} (x : d.tateLevel h m) (hx : x.val ∈ G.uOrder q)
    (hn : e.readAt m i x ≠ 0) : q ≤ d.degree i.val := by
  let V := G.tateUntwist h.smooth
  let s := d.split V.rep
  let p := d.orderSectionData h
  obtain ⟨g,hg⟩ := e.readAt_detects hn
  have ht : V.act g x.val ∈ G.uOrder q :=
    (V.act_rep g x.val) ▸ h.uOrder_stable q g x.val hx
  have hp := s.proj_mem (S := G.uOrder q) (fun t _ => h.uOrder_stable q t) ht i.val
  have hh := s.proj_highest ((p.parameters.contracts p.positive).rational V.rep).1
    (d.W_act V x.property g) (i := i.val) (e.readAt_height hn)
  exact (d.highest_order_nat h hg hh q).mp hp

theorem HeightIso.order_support_le (e : d.HeightIso (G.tateUntwist h.smooth)) (m : ℤ) (q : ℕ) :
    (d.orderInHeight h m q).map (e.sectionsAt m) ≤
      d.sectionSupport ((d.orderLabels h).aboveRow m q) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [d.mem_sectionSupport]
  intro i hi
  change e.readAt m i x = 0
  by_contra hn
  exact hi ((d.orderLabels h).mem_aboveRow.mpr
    ⟨e.readAt_height hn,e.order_bound h x hx hn⟩)

variable (d)

theorem orderInHeight_anti (m : ℤ) : Antitone (d.orderInHeight h m) :=
  fun _ _ hq => (d.tateChain h).stepImage_mono m (G.uOrder_anti hq)

theorem orderInHeight_zero (m : ℤ) : d.orderInHeight h m 0 = ⊤ := by
  rw [orderInHeight,G.uOrder_zero,Increasing.stepImage_top]

theorem orderInHeight_finite (m : ℤ) (q : ℕ) : Module.Finite K (d.orderInHeight h m q) := by
  let : Module.Finite K ((d.tateChain h).space m) := (d.bifiltration_size h m).1
  let : Module.Finite K ((d.tateChain h).stepQuotient m) := inferInstance
  exact Module.Finite.of_injective _ (d.orderInHeight h m q).subtype_injective

theorem orderInHeight_size_step (m : ℤ) (q : ℕ) :
    Module.finrank K (d.orderInHeight h m q) =
      (∑ i ∈ (d.orderLabels h).jointRow m q, Module.finrank K (d.nabla i.val)) +
        Module.finrank K (d.orderInHeight h m (q+1)) := by
  let := d.orderInHeight_finite h m q
  let e := Submodule.comapSubtypeEquivOfLe (d.orderInHeight_anti h m (Nat.le_succ q))
  rw [← d.jointSize h m q,← e.finrank_eq]
  exact (BiOrder.Compatible.next G.uOrder (d.tateChain h) m q).finrank_quotient_add_finrank.symm

theorem aboveRow_zero (m : ℤ) : (d.orderLabels h).aboveRow m 0 = (d.orderLabels h).row m := by
  ext i
  rw [Expansion.mem_aboveRow,Expansion.mem_row]
  exact and_iff_left ((d.ext_character h).nonnegative i)

omit h [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Expansion.sum_aboveRow {d : F.Data} (e : d.Expansion) (m q : ℤ)
    (f : d.Λ → ℕ) :
    ∑ i ∈ e.aboveRow m q, f i =
      ∑ i ∈ e.jointRow m q, f i + ∑ i ∈ e.aboveRow m (q+1), f i := by
  classical
  have hd : Disjoint (e.jointRow m q) (e.aboveRow m (q+1)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rw [e.mem_jointRow] at hi
    rw [e.mem_aboveRow] at hj
    omega
  rw [← Finset.sum_union hd]
  congr 1
  ext i
  rw [Finset.mem_union,e.mem_aboveRow,e.mem_jointRow,e.mem_aboveRow]
  omega

theorem orderInHeight_size (m : ℤ) (q : ℕ) :
    Module.finrank K (d.orderInHeight h m q) =
      ∑ i ∈ (d.orderLabels h).aboveRow m q, Module.finrank K (d.nabla i.val) := by
  induction q with
  | zero =>
    obtain ⟨e,_⟩ := (d.weights_and_degrees h).tate.height
    rw [Nat.cast_zero,d.aboveRow_zero h,d.orderInHeight_zero h,finrank_top]
    exact (e.rowEquiv (d.orderLabels h) m).finrank_eq.trans
      (d.sectionSupport_size (d.ext_character h).finite_sections _)
  | succ q ih =>
    rw [d.orderInHeight_size_step h m q,(d.orderLabels h).sum_aboveRow] at ih
    rw [Nat.cast_succ]
    exact Nat.add_left_cancel ih

/-- Even before passing to the next order quotient, the filtration on
a fixed Tate height quotient is the sum of the indicated whole sections. -/
theorem HeightIso.order_support {d : F.Data} (e : d.HeightIso (G.tateUntwist h.smooth))
    (m : ℤ) (q : ℕ) :
    (d.orderInHeight h m q).map (e.sectionsAt m) =
      d.sectionSupport ((d.orderLabels h).aboveRow m q) := by
  let := d.sectionSupport_finite (d.ext_character h).finite_sections
    ((d.orderLabels h).aboveRow m q)
  apply Submodule.eq_of_le_of_finrank_le (e.order_support_le h m q)
  rw [← (Submodule.equivMapOfInjective (e.sectionsAt m) (e.sectionsAt_injective m)
     (d.orderInHeight h m q)).finrank_eq,
    d.sectionSupport_size (d.ext_character h).finite_sections,d.orderInHeight_size h]

end CharTwo.AffineGroup.Flag.Data
