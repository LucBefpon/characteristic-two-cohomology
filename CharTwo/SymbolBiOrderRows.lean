import CharTwo.SymbolBiOrderLinear

/-! # Finite rows of the actual induced sections -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} [Infinite K] (d : F.Data)

/-- The summands with labels in a given finite subset. -/
def sectionSupport (S : Finset d.Λ) : Submodule K d.SectionSum :=
  ⨅ i : d.Λ, ⨅ _ : i ∉ S, LinearMap.ker (DirectSum.component K _ d.cartanFamily.coefficient i)

theorem mem_sectionSupport (S : Finset d.Λ) (x : d.SectionSum) :
    x ∈ d.sectionSupport S ↔ ∀ i ∉ S, x i = 0 := by
  simp only [sectionSupport,Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

theorem support_entry {S : Finset d.Λ} {i : d.Λ} (hi : i ∈ S) (x : d.nabla i.val) :
    d.sectionEntry i x ∈ d.sectionSupport S := by
  rw [d.mem_sectionSupport]
  exact fun j hj => d.sectionEntry_other (i := i) (j := j) (fun e => hj (e ▸ hi)) x

def sectionRead (S : Finset d.Λ) :
    d.sectionSupport S →ₗ[K] (∀ i : S, d.nabla i.val.val) :=
  LinearMap.pi fun i => (DirectSum.component K _ d.cartanFamily.coefficient i.val).domRestrict _

theorem sectionRead_apply (S : Finset d.Λ) (x : d.sectionSupport S) (i : S) :
    d.sectionRead S x i = x.val i.val := rfl

theorem sectionRead_bijective (S : Finset d.Λ) : Function.Bijective (d.sectionRead S) := by
  classical
  constructor
  · intro x y h
    apply Subtype.ext
    apply DirectSum.ext
    intro i
    by_cases hi : i ∈ S
    · exact congrFun h ⟨i,hi⟩
    · exact ((d.mem_sectionSupport S x.val).mp x.property i hi).trans
        ((d.mem_sectionSupport S y.val).mp y.property i hi).symm
  intro y
  let z := ∑ i : S, d.sectionEntry i.val (y i)
  have hz : z ∈ d.sectionSupport S :=
    Submodule.sum_mem _ fun i _ => d.support_entry i.property (y i)
  refine ⟨⟨z,hz⟩,funext fun i => ?_⟩
  change DirectSum.component K _ d.cartanFamily.coefficient i.val z = y i
  dsimp only [z]
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact d.sectionEntry_same _ _
  · exact fun j _ hj => d.sectionEntry_other (fun e => hj (Subtype.ext e)) _

def sectionReadEquiv (S : Finset d.Λ) :
    d.sectionSupport S ≃ₗ[K] (∀ i : S, d.nabla i.val.val) :=
  LinearEquiv.ofBijective _ (d.sectionRead_bijective S)

theorem sectionSupport_finite (fin : d.FiniteSections) (S : Finset d.Λ) :
    Module.Finite K (d.sectionSupport S) := by
  let : ∀ i : S, Module.Finite K (d.nabla i.val.val) := fun i => fin i.val
  exact Module.Finite.of_injective (d.sectionRead S) (d.sectionRead_bijective S).1

theorem sectionSupport_size (fin : d.FiniteSections) (S : Finset d.Λ) :
    Module.finrank K (d.sectionSupport S) = ∑ i ∈ S, Module.finrank K (d.nabla i.val) := by
  let : ∀ i : S, Module.Finite K (d.nabla i.val.val) := fun i => fin i.val
  rw [(d.sectionReadEquiv S).finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_attach S (fun i : d.Λ => Module.finrank K (d.nabla i.val))

theorem sectionSupport_row (hex : d.Expansion) (m : ℤ) :
    d.sectionSupport (hex.row m) = d.sectionPiece d.height m := by
  ext x
  simp only [d.mem_sectionSupport,hex.mem_row,d.mem_sectionPiece,ne_eq]

namespace HeightIso
variable {d} {X : G.AlgebraAction B} (e : d.HeightIso X)

def sectionsAt (m : ℤ) : (d.heightFiltration X).stepQuotient m →ₗ[K] d.SectionSum :=
  e.direct.toLinearMap.comp (DirectSum.lof K ℤ (d.heightFiltration X).stepQuotient m)

theorem sectionsAt_class (m : ℤ) (x : d.W X.rep m) :
    e.sectionsAt m ((d.heightFiltration X).stepClass m x) =
      e.direct (d.heightTerm X m x.val x.property) := rfl

theorem sectionsAt_injective (m : ℤ) : Function.Injective (e.sectionsAt m) :=
  e.direct.injective.comp (Representation.insert_injective (K := K)
    (d.heightFiltration X).stepQuotient m)

theorem sectionsAt_range (m : ℤ) :
    LinearMap.range (e.sectionsAt m) = d.sectionPiece d.height m := by
  ext x
  obtain ⟨z,rfl⟩ := e.direct.surjective x
  rw [e.direct_height]
  exact ⟨fun ⟨y,hy⟩ => ⟨y,e.direct.injective hy⟩,fun ⟨y,hy⟩ => ⟨y,congrArg e.direct hy⟩⟩

def rowEquiv (hex : d.Expansion) (m : ℤ) :
    (d.heightFiltration X).stepQuotient m ≃ₗ[K] d.sectionSupport (hex.row m) :=
  (LinearEquiv.ofInjective _ (e.sectionsAt_injective m)).trans
    (LinearEquiv.ofEq _ _ ((e.sectionsAt_range m).trans (d.sectionSupport_row hex m).symm))

theorem rowEquiv_apply (hex : d.Expansion) (m : ℤ)
    (x : (d.heightFiltration X).stepQuotient m) :
    (e.rowEquiv hex m x).val = e.sectionsAt m x := rfl

include e in
theorem height_size (hex : d.Expansion) (fin : d.FiniteSections) (m : ℤ) :
    Module.Finite K (d.W X.rep m) ∧ Module.finrank K (d.W X.rep m) = hex.size m := by
  suffices ∀ n : ℕ, ∀ j : ℤ, j < n →
      Module.Finite K (d.W X.rep j) ∧ Module.finrank K (d.W X.rep j) = hex.size j from
    this (m.toNat+1) m (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    have hn : j < 0 := by omega
    rw [e.W_negative hn, Expansion.size, hex.upto_neg hn]
    exact ⟨inferInstance,by simp⟩
  | succ n ih =>
    intro j hj
    obtain ⟨hf,he⟩ := ih (j-1) (by omega)
    let J := d.heightFiltration X
    let t : J.lowerStep j ≃ₗ[K] d.W X.rep (j-1) :=
      Submodule.comapSubtypeEquivOfLe (d.W_mono X.rep (show j-1 ≤ j by omega))
    let r := e.rowEquiv hex j
    let := d.sectionSupport_finite fin (hex.row j)
    let : Module.Finite K (J.lowerStep j) := Module.Finite.of_injective t.toLinearMap t.injective
    let : Module.Finite K (J.stepQuotient j) :=
      Module.Finite.of_injective r.toLinearMap r.injective
    let : Module.Finite K (J.space j) := Module.Finite.of_submodule_quotient (J.lowerStep j)
    refine ⟨this,?_⟩
    change Module.finrank K (J.space j) = _
    rw [← (J.lowerStep j).finrank_quotient_add_finrank,t.finrank_eq,he]
    change Module.finrank K (J.stepQuotient j) + _ = _
    rw [r.finrank_eq,d.sectionSupport_size fin,add_comm]
    exact (hex.sum_upto j (fun i : d.Λ => Module.finrank K (d.nabla i.val))).symm

end HeightIso
end CharTwo.AffineGroup.Flag.Data
