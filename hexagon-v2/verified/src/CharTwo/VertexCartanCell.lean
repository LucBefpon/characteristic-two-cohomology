import CharTwo.VertexRho
import CharTwo.VertexFCellPairing
import CharTwo.VertexCartanHeight
import CharTwo.CartanFraction

/-!
# The Cartier criterion on the actual ordered positive cell

The map here is restriction of the given regular functions to the
ordered product of positive root parameters. A twisted operator on
that polynomial ring will give the exact pairing on d.Cartan if it
preserves the indicated induced modules and has the two specified
low-weight values. No condition is imposed at a fictitious central
cover of the character lattice.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.OrdinaryData

open Vertex Vertex.FRegular MvPolynomial
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    (p : d.OrdinaryData)

abbrev chart := p.parameters.upperChart

def restrictions : Subalgebra K (Poly ↥d.roots K) where
  carrier := {z | ∃ (i : d.Λ) (x : A), x ∈ d.inducedSpace i.val ∧ p.chart x = z}
  zero_mem' := ⟨0,0,Submodule.zero_mem _,map_zero _⟩
  one_mem' := ⟨0,1,inducedSpace_one,map_one _⟩
  algebraMap_mem' c := ⟨0,algebraMap K A c,by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (inducedSpace_one (d := d)),p.chart.commutes c⟩
  add_mem' := by
    rintro _ _ ⟨i,x,hx,rfl⟩ ⟨j,y,hy,rfl⟩
    refine ⟨i+j,x*p.topSection j + p.topSection i*y,Submodule.add_mem _
      (inducedSpace_mul hx (p.topSection_mem j)) (inducedSpace_mul (p.topSection_mem i) hy),?_⟩
    rw [map_add,map_mul,map_mul,p.topSection_chart,p.topSection_chart,mul_one,one_mul]
  mul_mem' := by
    rintro _ _ ⟨i,x,hx,rfl⟩ ⟨j,y,hy,rfl⟩
    exact ⟨i+j,x*y,inducedSpace_mul hx hy,map_mul _ _ _⟩

/-- Preservation of sections is asked for all half-weights in Γ,
including those outside the dominant chamber. -/
def CartierStable (p : d.OrdinaryData) : Prop :=
  ∀ i ∈ d.Γ, ∀ x ∈ d.inducedSpace ((∑ a ∈ d.roots, a) + (i+i)),
    ∃ y ∈ d.inducedSpace i, p.chart y = cartier K ↥d.roots (p.chart x)

/-- Two sections in weight 2ρ, one restricting to the square of
the other. The odd-exponent operator on the first gives one. -/
def CartierSection (p : d.OrdinaryData) : Prop :=
  ∃ x y : A, x ∈ d.inducedSpace (∑ a ∈ d.roots, a) ∧
    y ∈ d.inducedSpace (∑ a ∈ d.roots, a) ∧ p.chart y = (p.chart x)^2 ∧
      cartier K ↥d.roots (p.chart x) = 1

variable [IsDomain A] (h : p.parameters.RootSpaces) (hc : F.T.SelfCentralizing)

def cellMap (h : p.parameters.RootSpaces) (hc : F.T.SelfCentralizing) :
    Cell d.cartanFamily ↥d.roots where
  res i := p.chart.toLinearMap.comp ((d.asFunction p.separates).toLinearMap.comp (d.cartanFamily.incl i))
  injective i := by
    intro x y he
    have he' := h.chart_injective hc (d.asFunction_mem p.separates i x)
      (d.asFunction_mem p.separates i y) he
    exact Subtype.ext ((d.asFunction_incl p.separates _ _).symm.trans
      ((congrArg G.regular he').trans (d.asFunction_incl p.separates _ _)))
  one := by
    change p.chart (d.asFunction p.separates (d.cartanFamily.incl _ _)) = 1
    rw [IndexedAlgebra.incl_unit,map_one,map_one]
  product i j x y := by
    change p.chart (d.asFunction p.separates (d.cartanFamily.incl _ _)) = _
    rw [← d.cartanFamily.incl_mul,map_mul,map_mul]
    rfl

theorem cellMap_res {i : d.Λ} {x : A} (hx : x ∈ d.inducedSpace i.val) :
    (p.cellMap h hc).res i ⟨G.regular x,hx⟩ = p.chart x := by
  change p.chart (d.asFunction p.separates (d.cartanFamily.incl i ⟨G.regular x,hx⟩)) = _
  rw [d.asFunction_of_mem p.separates hx]

theorem cell_pure {i : d.Λ} {x : A} (hx : x ∈ d.inducedSpace i.val) :
    ∃ z : d.Cartan, (p.cellMap h hc).Pure i z (p.chart x) :=
  ⟨_,_,rfl,p.cellMap_res h hc hx⟩

theorem cell_full (hw : ∀ i, X i ∈ p.restrictions) : (p.cellMap h hc).Full := by
  constructor
  · intro i
    obtain ⟨x,hx⟩ := p.cell_pure h hc (i := i) (p.topSection_mem i)
    rw [p.topSection_chart] at hx
    exact ⟨x,hx⟩
  intro q
  have hq : q ∈ p.restrictions := by
    induction q using MvPolynomial.induction_on with
    | C a => exact p.restrictions.algebraMap_mem a
    | add _ _ hx hy => exact p.restrictions.add_mem hx hy
    | mul_X x i hx => exact p.restrictions.mul_mem hx (hw i)
  obtain ⟨i,x,hx,rfl⟩ := hq
  exact ⟨i,p.cell_pure h hc hx⟩

theorem cell_small (hs : p.CartierSection) :
    (p.cellMap h hc).Small (regularWeight h.support.signed p.opposes) := by
  obtain ⟨x,y,hx,hy,hxy,he⟩ := hs
  let δ := regularWeight h.support.signed p.opposes
  obtain ⟨a,ha⟩ := p.cell_pure h hc (i := δ) hx
  obtain ⟨b,hb⟩ := p.cell_pure h hc (i := δ) hy
  rw [hxy] at hb
  exact ⟨_,_,_,ha,hb,he⟩

theorem cell_stable (hs : p.CartierStable) :
    (p.cellMap h hc).Stable (regularWeight h.support.signed p.opposes) := by
  let δ := regularWeight h.support.signed p.opposes
  refine ⟨regularWeight_chamber _ _,fun i x => ?_,fun i j k hijk hj x => ?_⟩
  · obtain ⟨y,hy,he⟩ := hs i.val i.property.1 _ (d.asFunction_mem p.separates (key δ i) x)
    exact ⟨⟨G.regular y,hy⟩,(p.cellMap_res h hc hy).trans he⟩
  let l := k.val-i.val
  have hl : l ∈ d.Γ := d.Γ.sub_mem k.property.1 i.property.1
  have he : j.val = δ.val+(l+l) := by
    have h' : (i.val+i.val)+j.val = δ.val+(k.val+k.val) := congrArg Subtype.val hijk
    unfold l
    rw [← add_sub_add_comm,← add_sub_assoc,← h']
    abel
  have hx := d.asFunction_mem p.separates j x
  rw [he] at hx
  obtain ⟨y,hy,hy'⟩ := hs _ hl _ hx
  have hz : y = 0 := by
    by_contra hn
    have hn' : G.Induced d.weights l ≠ ⊥ := by
      intro hb
      have hm := d.mem_inducedSpace.mp hy
      rw [hb,Submodule.mem_bot] at hm
      exact hn (p.big.regular_injective (hm.trans (map_zero _).symm))
    have hd := induced_dominant p.big p.parameters (p.parameters.contracts p.positive) hn'
    exact hj ⟨⟨l,hl,hd⟩,Subtype.ext he⟩
  rw [hz,map_zero] at hy'
  exact hy'.symm

include h hc in
theorem pairing_on_cell (hs : p.CartierStable) (ht : p.CartierSection)
    (hw : ∀ i, X i ∈ p.restrictions) (hd : ringKrullDim d.Cartan = d.D) :
    Free.RegularPairing K d.degreePart := by
  let := d.cartan_domain_of_separating p.separates
  have h0 := p.expansion.degree_connected (p.finite 0)
  exact (p.cell_stable h hc hs).pairing (p.cell_full h hc hw) (p.cell_small h hc ht)
    (u := fun i => d.degree i.val) (fun i j => d.degree_add _ _) d.degree_nonneg h0
    (regularWeight_degree h.support p.opposes p.expansion p.representative.involutive) hd

end CharTwo.AffineGroup.Flag.Data.OrdinaryData
