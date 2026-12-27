import CharTwo.BarGradedSections

/-!
# Direct sum to direct sum form of the height comparison

The negative pieces vanish, including for the actual filtration itself.
The height-zero piece is the zero-weight costandard module under the
cascade expansion identity.
-/

noncomputable section

namespace CharTwo.AffineGroup.Flag.Data

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} [Infinite K] {d : F.Data} {X : G.AlgebraAction B}

namespace HeightIso

variable (e : d.HeightIso X)

def direct : d.HeightSum X ≃ₐ[K] d.SectionSum :=
  (d.heightFiltration X).stepSumEquiv.trans (e.equiv.trans d.sectionEquiv.symm)

theorem direct_apply (z : d.HeightSum X) :
    d.sectionEquiv (e.direct z) = e.equiv ((d.heightFiltration X).stepSumEquiv z) :=
  d.sectionEquiv.apply_symm_apply _

theorem direct_term (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m) :
    d.sectionEquiv (e.direct (d.heightTerm X m x hx)) = e.equiv (d.leading X m x hx) :=
  (e.direct_apply _).trans (congrArg e.equiv ((d.heightFiltration X).stepSumEquiv_term m ⟨x,hx⟩))

theorem direct_coeff (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m) (i : d.Λ) :
    (e.direct (d.heightTerm X m x hx) i).val = (e.equiv (d.leading X m x hx)).val.coeff i := by
  rw [← d.sectionEquiv_coeff,e.direct_term]

theorem direct_action (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m) (g : G.Point K)
    (i : d.Λ) (y : G.Point K) :
    (e.direct (d.heightTerm X m (X.act g x) (d.W_act X hx g)) i).val y =
      (e.direct (d.heightTerm X m x hx) i).val (g⁻¹*y) := by
  rw [e.direct_coeff,e.direct_coeff]
  exact e.action m x hx g i y

theorem direct_height (m : ℤ) (z : d.HeightSum X) :
    e.direct z ∈ d.sectionPiece d.height m ↔ z ∈ (d.heightFiltration X).stepSummand m := by
  change d.sectionEquiv (e.direct z) ∈ d.cartanPiece d.height m ↔ _
  rw [e.direct_apply,e.height]
  exact (d.heightFiltration X).stepSumEquiv_grade m z

theorem direct_height_iff (m : ℤ) (z : d.HeightSum X) :
    (∀ i : d.Λ, d.height i.val ≠ m → e.direct z i = 0) ↔
      z ∈ (d.heightFiltration X).stepSummand m :=
  (d.mem_sectionPiece d.height m _).symm.trans (e.direct_height m z)

theorem direct_induced (P : Submodule K B) (f : F.P → ℤ) (q : ℤ)
    (hf : ∀ z : d.GrW X, e.equiv z ∈ d.cartanPiece f q ↔ d.inducedPiece X P z)
    (z : d.HeightSum X) :
    e.direct z ∈ d.sectionPiece f q ↔ z ∈ (d.heightFiltration X).stepPart P := by
  change d.sectionEquiv (e.direct z) ∈ d.cartanPiece f q ↔ _
  rw [e.direct_apply,hf,d.heightSum_piece]

theorem direct_zero (hex : d.Expansion) (z : d.HeightSum X) :
    e.direct z ∈ LinearMap.range (d.sectionEntry 0) ↔
      z ∈ (d.heightFiltration X).stepSummand 0 := by
  rw [← d.sectionPiece_zero (f := d.height) (fun _ => hex.height_eq_zero),e.direct_height]

include e

theorem heightSummand_negative {m : ℤ} (hm : m < 0) :
    (d.heightFiltration X).stepSummand m = ⊥ := by
  refine le_bot_iff.mp fun z hz => ?_
  have he := (e.direct_height m z).mpr hz
  rw [d.sectionPiece_negative d.height_nonneg hm,Submodule.mem_bot] at he
  rw [Submodule.mem_bot]
  exact e.direct.injective (he.trans (map_zero _).symm)

theorem heightQuotient_negative {m : ℤ} (hm : m < 0) :
    Subsingleton ((d.heightFiltration X).stepQuotient m) := by
  let J := d.heightFiltration X
  suffices ∀ z : J.stepQuotient m, z = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro z
  obtain ⟨x,rfl⟩ := J.stepClass_surjective m z
  have h := J.stepTerm_mem m x
  rw [show J.stepSummand m = ⊥ from e.heightSummand_negative hm,Submodule.mem_bot] at h
  exact (J.stepClass_zero_iff x).mpr ((J.stepTerm_zero_iff m x).mp h)

theorem W_negative {m : ℤ} (hm : m < 0) : d.W X.rep m = ⊥ := by
  refine le_bot_iff.mp fun x hx => ?_
  have h (n : ℕ) : x ∈ d.W X.rep (m-n) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,sub_zero] using hx
    | succ n ih =>
      rw [Nat.cast_succ,← sub_sub]
      have he : d.W X.rep (m-n) = d.W X.rep (m-n-1) :=
        ((d.heightFiltration X).stepQuotient_trivial_iff _).mp
          (e.heightQuotient_negative (by omega))
      rwa [← he]
  rw [Submodule.mem_bot,← (d.split X.rep).sum_proj x]
  apply Finset.sum_eq_zero
  intro i _
  have hi : m - ↑(m-d.height i+1).toNat < d.height i := by omega
  exact (d.split X.rep).bound (h _) i hi

def heightZeroEquiv :
    (d.W X.rep 0) ≃ₗ[K] (d.heightFiltration X).stepQuotient 0 :=
  LinearEquiv.ofBijective ((d.heightFiltration X).stepClass 0)
    ((d.heightFiltration X).stepClass_bijective (e.W_negative (by decide)))

end HeightIso
end CharTwo.AffineGroup.Flag.Data
