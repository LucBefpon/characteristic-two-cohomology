import RealizationContracted
import RealizationLimit
import CharTwo.VertexTorusStructure
import CharTwo.SymbolIndexRoots

/-! # The contracted product is the chosen Borel

Normalize the connected centralizer by the element exchanging the
two Borels. Their specified intersection then forces the connected
centralizer to equal the torus. The equivariant formal path at weight
zero gives the same conclusion on Lie algebras.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data} {η : D.Y} [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B]
  [IsDomain B]

theorem contractedBorel (h : ∀ a ∈ E.roots, 0 < Lattice.pair a η) :
    D.T.central ⊤ ⊔ D.T.rising η = D.plus := by
  apply D.positive.2 _ (contractedProduct D.T D.maximal H.separating_of_reduced η)
  intro x hx
  let b : D.plus := ⟨x,hx⟩
  have hc := limitCentral h b
  have hu := limitContracts h H.separating_of_reduced b
  have he := (D.T.central ⊤ ⊔ D.T.rising η).mul_mem
    ((show D.T.central ⊤ ≤ D.T.central ⊤ ⊔ D.T.rising η from le_sup_left) hc)
    ((show D.T.rising η ≤ D.T.central ⊤ ⊔ D.T.rising η from le_sup_right) hu)
  rw [mul_inv_cancel_left] at he
  exact he

omit [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B] in
theorem longestNormalizes {n : H.Point L} (hn : D.Implements n E.w₀.toLinearMap) :
    ∀ t, t ∈ D.T.τ.range ↔ (n⁻¹)⁻¹*t*n⁻¹ ∈ D.T.τ.range := by
  intro t
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,hy,_⟩ := hn.inv_equiv x
    exact ⟨_,hy.symm⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,_⟩ := hn x
  refine ⟨y,?_⟩
  rw [← hy,hx,inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right]

theorem centralEq (hp : E.PositiveHeights) : D.T.central ⊤ = D.T.τ.range := by
  have hle : D.T.central ⊤ ≤ D.plus := by
    rw [← contractedBorel (η := E.twiceRho) (E := E) hp]
    exact le_sup_left
  refine le_antisymm ?_ (D.T.le_central le_top)
  intro x hx
  rw [← D.opposite]
  refine ⟨hle hx,?_⟩
  obtain ⟨n,hb,hn⟩ := E.longest
  have hh := D.T.central_normalized (longestNormalizes (E := E) hn) x hx
  have he := (hb _).mp (hle hh)
  change x ∈ D.minus
  simpa only [inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using he

theorem borelHalf (hp : E.PositiveHeights) (h : ∀ a ∈ E.roots, 0 < Lattice.pair a η) :
    D.T.half η = D.plus := by
  rw [Torus.half,← centralEq hp]
  exact contractedBorel h

theorem torusFormal {a : D.P} {v : H.lie} (E : D.Data) (hv : D.T.Weight a v) :
    ∃ p : D.T.FormalPath ⊤ a, p.q 1 = v.val.lin := by
  obtain ⟨f,hf⟩ := formal E (smoothTarget H) H.separating_of_reduced hv
  exact ⟨⟨f.q,f.jet,f.weight⟩,hf⟩

theorem centralLie (hp : E.PositiveHeights) : D.T.SelfCentralizing := by
  intro v hv
  rw [← centralEq hp]
  obtain ⟨p,he⟩ := torusFormal E hv
  have ht : H.Closed ((⊤ : Subgroup (H.Point L)) : Set (H.Point L)) :=
    fun _ hn => (hn (Subgroup.mem_top _)).elim
  intro x hx
  rw [← he]
  exact p.vanish_locus (x := x) (fun _ hg => hx _ (p.locus_central ht hg)) 1

#print axioms contractedBorel
#print axioms centralEq
#print axioms borelHalf
#print axioms centralLie
end PhaseTwo.Manuscript.Forms.Realization
