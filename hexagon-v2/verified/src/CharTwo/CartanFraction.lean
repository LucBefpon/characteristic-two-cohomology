import CharTwo.SectionData

/-!
# From the ordered cell to bounded fractions of sections

Restriction to U sets every normalized highest section equal to one.
The ring of pairs records a polynomial on the cell together with its
value after division by the highest section of the same character.
-/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open MvPolynomial
noncomputable section
set_option autoImplicit false
section
open CharTwo.Lattice
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (p : d.SectionData)

def testSection (j : d.Λ) (i : d.roots) : A :=
  G.regularL (p.parameters.root _ i.property).n (p.topSection j)

theorem testSection_mem (j : d.Λ) (i : d.roots) :
    p.testSection j i ∈ d.inducedSpace j.val :=
  d.inducedSpace_stable _ _ _ (p.topSection_mem _)

theorem testSection_covariant (j : d.Λ) (i : d.roots) :
    Polar.Covariant (fun b : d.roots => b.val)
      (Lattice.pair j.val (d.coroot i.val) • i.val) (p.parameters.upperChart (p.testSection j i)) := by
  intro t z
  let r := p.parameters.root i.val i.property
  have hw : p.testSection j i ∈ d.weights.eig G.regularL (d.rootReflection i.val j.val) :=
    r.implements.weight (p.topSection_high j).1
  rw [RootGroups.upperChart_at,RootGroups.upperChart_at,p.parameters.word_torus,
    d.inducedSpace_value (p.testSection_mem j i) hw,reflection_apply,sub_sub_cancel]

variable [CharP K 2]

theorem testSection_at (j : d.Λ) (i : d.roots) :
    aeval (Polar.axis K i) (p.parameters.upperChart (p.testSection j i)) = 1 := by
  let r := p.parameters.root _ i.property
  rw [RootGroups.upperChart_at,RootGroups.word_axis,testSection,G.regular_left,Root.inv]
  have hv := (d.mem_inducedSpace.mp (p.topSection_mem j)).2.1 1 (r.minus.u 1) (r.negative 1)
  rw [one_mul,r.minus.involution,p.topSection_one,r.gauss_one,mul_assoc] at hv
  have ht := p.topSection_upper j (r.positive 1) (r.n*r.plus.u 1)
  rw [r.plus.involution] at ht
  exact ht.symm.trans hv

theorem upperChart_finite [IsAlgClosed K] (s : d.Signed) (hr : d.NoDouble)
    (B : Subalgebra K (MvPolynomial ↥d.roots K))
    (hb : ∀ i, p.parameters.upperChart (p.testSection (regularWeight s p.opposes) i) ∈ B) :
    Module.Finite B (MvPolynomial ↥d.roots K) := by
  let j := regularWeight s p.opposes
  let m (i : d.roots) := (Lattice.pair j.val (d.coroot i.val)).toNat
  have hm (i : d.roots) : (m i : ℤ) = Lattice.pair j.val (d.coroot i.val) :=
    Int.toNat_of_nonneg (regularWeight_pos s p.opposes i).le
  apply Polar.finite_of_axes (hr.directions p.positive) m
    (fun i => by have := regularWeight_pos s p.opposes i; unfold m j; omega) _
    (fun i => ?_) (p.testSection_at j) B hb
  rw [hm]
  exact p.testSection_covariant _ _

end

variable {K A L : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (p : d.SectionData) [Field L] [Algebra K L] (j : A →ₐ[K] L)

def pairs : Subalgebra K ((MvPolynomial ↥d.roots K) × L) where
  carrier := {z | ∃ (i : d.Λ) (x : A), x ∈ d.inducedSpace i.val ∧
    p.parameters.upperChart x = z.1 ∧ j x = z.2 * j (p.topSection i)}
  one_mem' := ⟨0,1,inducedSpace_one,map_one _,by
    change j 1 = 1 * _
    rw [p.topSection_zero,map_one,one_mul]⟩
  zero_mem' := ⟨0,0,Submodule.zero_mem _,map_zero _,by rw [map_zero,Prod.snd_zero,zero_mul]⟩
  algebraMap_mem' c := ⟨0,algebraMap K A c,by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (inducedSpace_one (d := d)),p.parameters.upperChart.commutes c,by
    change j _ = algebraMap K L c * _
    rw [p.topSection_zero,map_one,mul_one,j.commutes]⟩
  mul_mem' := by
    rintro u v ⟨i,x,hx,ex,fx⟩ ⟨k,y,hy,ey,fy⟩
    refine ⟨i+k,x*y,inducedSpace_mul hx hy,?_,?_⟩
    · rw [map_mul,ex,ey,Prod.fst_mul]
    rw [map_mul,fx,fy,Prod.snd_mul,← p.topSection_mul,map_mul,mul_mul_mul_comm]
  add_mem' := by
    rintro u v ⟨i,x,hx,ex,fx⟩ ⟨k,y,hy,ey,fy⟩
    refine ⟨i+k,x * p.topSection k + p.topSection i * y,?_,?_,?_⟩
    · exact Submodule.add_mem _ (inducedSpace_mul hx (p.topSection_mem k))
        (inducedSpace_mul (p.topSection_mem i) hy)
    · rw [map_add,map_mul,map_mul,ex,ey,p.topSection_chart,p.topSection_chart,mul_one,one_mul,
        Prod.fst_add]
    rw [map_add,map_mul,map_mul,fx,fy,Prod.snd_add,← p.topSection_mul,map_mul]
    ring

abbrev first : p.pairs j →ₐ[K] MvPolynomial ↥d.roots K :=
  (AlgHom.fst K _ _).comp (p.pairs j).val

abbrev second : p.pairs j →ₐ[K] L :=
  (AlgHom.snd K _ _).comp (p.pairs j).val

variable (hj : Function.Injective j)

omit [CharP K 2] [Algebra.FiniteType K A] in
include hj in
theorem denominator (i : d.Λ) : j (p.topSection i) ≠ 0 :=
  (map_ne_zero_iff j hj).mpr (p.topSection_ne i)

def ratio (hj : Function.Injective j) {i : d.Λ} {x : A} (hx : x ∈ d.inducedSpace i.val) :
    p.pairs j :=
  ⟨(p.parameters.upperChart x,j x / j (p.topSection i)),i,x,hx,rfl,
    (div_mul_cancel₀ _ (p.denominator j hj i)).symm⟩

variable [IsDomain A] (h : p.parameters.RootSpaces) (hc : F.T.SelfCentralizing)
include hj h hc

theorem first_injective : Function.Injective (p.first j) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨u,v⟩,i,x,hx,hu,he⟩ hz
  change u = 0 at hz
  have hx' := h.chart_detect hc hx (hu.trans hz)
  change j x = v * j (p.topSection i) at he
  rw [hx',map_zero] at he
  exact Subtype.ext (Prod.ext hz ((mul_eq_zero.mp he.symm).resolve_right (p.denominator j hj i)))

/-- Controlling the finitely many reflection coefficients in a single
regular highest-weight space controls all normalized sections. -/
theorem bound_ratios (hr : d.NoDouble) (V : Subalgebra K L)
    (hv : ∀ z : L, z ∈ V ∨ z⁻¹ ∈ V)
    (hb : ∀ i, let w := regularWeight h.support.signed p.opposes
      j (p.testSection w i) / j (p.topSection w) ∈ V)
    {i : d.Λ} {x : A} (hx : x ∈ d.inducedSpace i.val) :
    j x / j (p.topSection i) ∈ V := by
  refine Valuative.transfer (p.first j) (p.first_injective j hj h hc) (p.second j) V hv ?_
    (p.ratio j hj (i := i) hx)
  apply p.upperChart_finite h.support.signed hr
  intro b
  let w := regularWeight h.support.signed p.opposes
  exact ⟨p.ratio j hj (i := w) (p.testSection_mem w b),hb b,rfl⟩

end
end CharTwo.AffineGroup.Flag.Data.SectionData

namespace CharTwo.AffineGroup.Flag.Data.OrdinaryData
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (p : d.OrdinaryData)

theorem topSection_chart (i : d.Λ) : p.parameters.upperChart (p.topSection i) = 1 :=
  p.sectionData.topSection_chart i

end
end CharTwo.AffineGroup.Flag.Data.OrdinaryData
