import PhaseTwo.NormalSplitCut

/-! # Rational ground quotients, one label at a time -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

variable [CharP K 2] [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    {red : G.Reductive} {m : ℤ}
open HeightField

namespace Level
variable {hb} (q : Level red X Y d m hb)

omit [CharP K 2] [CharP L 2] [Algebra.FiniteType K A] in
theorem lift_section (i : q.labels) (s : Finset d.Λ) (hi : i.val ∈ s)
    (z : d.nabla i.val.val) :
    ∃ x ∈ q.block.part s, (G.extendField L).regular
      (NormalField.change hb (Scalar.Extends.original K L A) (q.map i) x) = z.val := by
  let v := (q.scale i)⁻¹ • z
  have hh : d.sectionEntry i.val v ∈ q.block.row.range := by
    rw [q.block.range]
    exact d.support_entry i.property v
  obtain ⟨x,hx⟩ := hh
  refine ⟨x.val,?_,?_⟩
  · rw [q.block.mem_part]
    exact ⟨x.property,(d.mem_sectionSupport s _).mp (hx.symm ▸ d.support_entry hi v)⟩
  rw [q.row i x,hx,d.sectionEntry_same]
  exact smul_inv_smul₀ (q.ne i) z.val

theorem lift_ground (i : q.labels) (s : Finset d.Λ) (hi : i.val ∈ s)
    (z : induced d i.val.val) : ∃ x ∈ q.cut s, q.map i x = z.val := by
  obtain ⟨x,hx,he⟩ := q.lift_section i s hi ⟨_,(induced_iff d i.val.val _).mp z.property⟩
  let ha := Scalar.Extends.original K L A
  have hs : NormalField.change hb ha (q.map i) x = Scalar.incl K L A z.val := by
    apply (G.extendField L).separating_of_smooth (red.extendField L).smooth
    exact fun g => congrFun he g
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  rw [← q.cut_scalar,mem_extendSpace] at hx
  refine ⟨_,hx u,?_⟩
  rw [← NormalField.change_part hb ha,hs,ha.part_apply,hu,one_smul]

open scoped Classical in
def factor (i : q.labels) (s : Finset d.Λ) (hi : i.val ∉ s) :
    GaloisFiltration.Factor X.rep G.leftRegular.rep (q.cut s) (q.cut (insert i.val s))
      (induced d i.val.val) where
  le := q.cut_mono (Finset.subset_insert _ _)
  stable := q.cut_stable _
  map := ((q.map i).comp (q.cut (insert i.val s)).subtype).codRestrict _ fun x =>
    q.map_mem i ((q.cut_iff _ _).mp x.property).1
  onto z := by
    obtain ⟨x,hx,he⟩ := q.lift_ground i _ (Finset.mem_insert_self _ s) z
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  ker x := by
    obtain ⟨hm,h⟩ := (q.cut_iff _ x.val).mp x.property
    rw [q.cut_iff]
    refine ⟨fun he => ⟨hm,fun j hj => ?_⟩,fun hx => Subtype.ext (hx.2 i hi)⟩
    by_cases e : j.val = i.val
    · obtain rfl : j = i := Subtype.ext e
      exact congrArg Subtype.val he
    exact h j (fun h' => (Finset.mem_insert.mp h').elim e hj)
  act v x := q.map_act i v x.val

end Level
end PhaseTwo.NormalSplit
