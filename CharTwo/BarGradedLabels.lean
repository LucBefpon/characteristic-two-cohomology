import CharTwo.BarGradedHeightAction

/-! # Individual nonzero sections and their two grading labels -/

noncomputable section

namespace CharTwo.AffineGroup.Flag.Data

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} [Infinite K] (d : F.Data)

theorem sectionEntry_injective (i : d.Λ) : Function.Injective (d.sectionEntry i) :=
  Representation.insert_injective (K := K) d.cartanFamily.coefficient i

theorem sectionEntry_same (i : d.Λ) (x : d.nabla i.val) : d.sectionEntry i x i = x := by
  change DirectSum.component K d.Λ d.cartanFamily.coefficient i
    (DirectSum.lof K d.Λ d.cartanFamily.coefficient i x) = x
  erw [DirectSum.component.of]
  simp
  rfl

theorem sectionEntry_other {i j : d.Λ} (h : i ≠ j) (x : d.nabla i.val) :
    d.sectionEntry i x j = 0 := by
  change DirectSum.component K d.Λ d.cartanFamily.coefficient j
    (DirectSum.lof K d.Λ d.cartanFamily.coefficient i x) = 0
  erw [DirectSum.component.of,dite_eq_right h]

theorem sectionEntry_mem (f : F.P → ℤ) (i : d.Λ) (x : d.nabla i.val) :
    d.sectionEntry i x ∈ d.sectionPiece f (f i.val) := by
  rw [d.mem_sectionPiece]
  intro j h
  exact d.sectionEntry_other (fun e => h (congrArg (fun i : d.Λ => f i.val) e.symm)) x

theorem sectionEntry_mem_iff (f : F.P → ℤ) (i : d.Λ) {x : d.nabla i.val} (hx : x ≠ 0) (q : ℤ) :
    d.sectionEntry i x ∈ d.sectionPiece f q ↔ f i.val = q := by
  refine ⟨fun hz => ?_,fun e => e ▸ d.sectionEntry_mem f i x⟩
  by_contra h
  exact hx ((d.sectionEntry_same i x).symm.trans ((d.mem_sectionPiece f q _).mp hz i h))

namespace HeightIso

variable {d} {X : G.AlgebraAction B} (e : d.HeightIso X)

/-- Embed one costandard module into the direct sum of height quotients. -/
def directSection (i : d.Λ) : d.nabla i.val →ₗ[K] d.HeightSum X :=
  e.direct.symm.toLinearMap.comp (d.sectionEntry i)

theorem directSection_apply (i : d.Λ) (x : d.nabla i.val) :
    e.direct (e.directSection i x) = d.sectionEntry i x :=
  e.direct.apply_symm_apply _

theorem directSection_injective (i : d.Λ) : Function.Injective (e.directSection i) :=
  e.direct.symm.injective.comp (d.sectionEntry_injective i)

theorem directSection_mul {i j : d.Λ} (x : d.nabla i.val) (y : d.nabla j.val) :
    e.directSection i x * e.directSection j y =
      e.directSection (i+j) ⟨x.val*y.val,d.nabla_mul x.property y.property⟩ := by
  apply e.direct.injective
  rw [map_mul,e.directSection_apply,e.directSection_apply,e.directSection_apply,d.section_mul]

theorem directSection_one : e.directSection 0 ⟨1,d.nabla_one⟩ = 1 := by
  apply e.direct.injective
  rw [e.directSection_apply,d.section_one,map_one]

theorem directSection_height (i : d.Λ) {x : d.nabla i.val} (hx : x ≠ 0) (m : ℤ) :
    e.directSection i x ∈ (d.heightFiltration X).stepSummand m ↔ d.height i.val = m := by
  rw [← e.direct_height,e.directSection_apply,d.sectionEntry_mem_iff d.height i hx]

theorem directSection_induced (P : Submodule K B) (f : F.P → ℤ) (q : ℤ)
    (hf : ∀ z : d.GrW X, e.equiv z ∈ d.cartanPiece f q ↔ d.inducedPiece X P z)
    (i : d.Λ) {x : d.nabla i.val} (hx : x ≠ 0) :
    e.directSection i x ∈ (d.heightFiltration X).stepPart P ↔ f i.val = q := by
  rw [← e.direct_induced P f q hf,e.directSection_apply,d.sectionEntry_mem_iff f i hx]

theorem directSection_test {hd : G.separating} {Y : G.AlgebraAction (d.HeightSum X)}
    {Z : G.AlgebraAction d.SectionSum} (hZ : SectionAction hd Z)
    (he : Y.Equivariant Z e.direct.toAlgHom) (i : d.Λ) :
    Representation.TestMap (Induced.rep hd d.weights i.val) Y.rep (e.directSection i) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  apply e.direct.injective
  have h (z : d.HeightSum X) : Z.rep.action u (e.direct z) = e.direct (Y.rep.action u z) :=
    he.on_rep u _
  rw [← h, e.directSection_apply,e.directSection_apply]
  exact (Bar.FiniteGroup.intertwines_all _ _ _).mp ((Representation.intertwines_test _ _ _).mpr
    (Representation.DirectAction.insert hZ i)) u x

end HeightIso
end CharTwo.AffineGroup.Flag.Data
