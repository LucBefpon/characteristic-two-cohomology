import RealizationExistence
import CharTwo.SymbolIndexCascade

/-! # Transport of the degree and root order across matched groups

Only one of the two groups needs a root-support theorem for cascade
transport. Pull the other recursion back and use uniqueness there.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Match
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
  {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E)

def symm : Match E d where
  wt := e.wt.symm
  positive := fun a => by
    obtain ⟨b,rfl⟩ := e.wt.surjective a
    rw [LinearEquiv.symm_apply_apply,e.positive]
  coroot := fun a ha b => by
    obtain ⟨x,rfl⟩ := e.wt.surjective a
    obtain ⟨y,rfl⟩ := e.wt.surjective b
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,e.coroot x ((e.positive x).mp ha)]

def trans {R C : Type} [Field R] [CommRing C] [Algebra R C] {J : AffineGroup R C}
    {U : J.Flag} {t : U.Data} (f : Match E t) : Match d t where
  wt := e.wt.trans f.wt
  positive a := (f.positive _).trans (e.positive a)
  coroot a ha b := (f.coroot _ ((e.positive a).mpr ha) _).trans (e.coroot _ ha b)

theorem roots : d.roots.image e.wt = E.roots := by
  ext x
  obtain ⟨a,rfl⟩ := e.wt.surjective x
  simp only [e.positive,Finset.mem_image,e.wt.injective.eq_iff,exists_eq_right]

theorem height (a : F.P) : E.height (e.wt a) = d.height a := by
  rw [Data.height_sum,Data.height_sum,← e.roots,Finset.sum_image e.wt.injective.injOn]
  exact Finset.sum_congr rfl fun _ ha => e.coroot _ ha a

theorem pullOrder {S : Finset F.P} {z : D.P}
    (hz : z ∈ AddSubmonoid.closure (S.image e.wt : Set D.P)) :
    e.wt.symm z ∈ AddSubmonoid.closure (S : Set F.P) := by
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [LinearEquiv.symm_apply_apply]
    exact AddSubmonoid.subset_closure hx
  | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact AddSubmonoid.add_mem _ hx hy

theorem rootOrder (x : F.P) :
    e.wt x ∈ AddSubmonoid.closure (E.roots : Set D.P) ↔
    x ∈ AddSubmonoid.closure (d.roots : Set F.P) := by
  constructor
  · rw [← e.roots]
    intro h
    simpa only [LinearEquiv.symm_apply_apply] using e.pullOrder h
  intro h
  rw [← e.symm.roots] at h
  exact e.symm.pullOrder h

theorem rootHighest {S : Finset F.P} {a : F.P} (h : Lattice.Highest S a) :
    Lattice.Highest (S.image e.wt) (e.wt a) := by
  refine ⟨Finset.mem_image_of_mem _ h.1,fun b hb hba => ?_⟩
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
  apply congrArg e.wt
  apply h.2 x hx
  simpa only [map_sub,LinearEquiv.symm_apply_apply] using e.pullOrder hba

theorem recursion {S C : Finset F.P} (hc : Lattice.Cascade d.coroot S C) (hs : S ⊆ d.roots) :
    Lattice.Cascade E.coroot (S.image e.wt) (C.image e.wt) := by
  induction hc with
  | empty => rw [Finset.image_empty];exact .empty
  | @step S C a ha _ ih =>
    rw [Finset.image_insert]
    refine .step (e.rootHighest ha) ?_
    rw [Finset.filter_image]
    simp only [e.coroot _ (hs ha.1)]
    exact ih ((Finset.filter_subset _ _).trans hs)

variable [Infinite K]

theorem cascade (h : d.RootSupport) : d.cascade.image e.wt = E.cascade := by
  have hc := e.symm.recursion E.recursion (Finset.Subset.refl _)
  rw [e.symm.roots] at hc
  have hu := h.component_cascade.unique ((h.subsystem.cascade_iff h.positive).mp hc)
  rw [hu,Finset.image_image,show e.wt ∘ e.symm.wt = id from funext e.wt.apply_symm_apply,
    Finset.image_id]

theorem degree (h : d.RootSupport) (a : F.P) : E.degree (e.wt a) = d.degree a := by
  rw [Data.degree_sum,Data.degree_sum,← e.cascade h,Finset.sum_image e.wt.injective.injOn]
  exact Finset.sum_congr rfl fun _ ha => e.coroot _ (d.recursion.subset ha) a

theorem longestOfExpansion (h : d.RootSupport) (hd : d.Expansion) (hE : E.Expansion) (a : F.P) :
    E.w₀ (e.wt a) = e.wt (d.w₀ a) := by
  apply (show e.wt a - E.w₀ (e.wt a) = e.wt a - e.wt (d.w₀ a) → _ from sub_right_inj.mp)
  rw [hE,← map_sub,hd,← e.cascade h,Finset.sum_image e.wt.injective.injOn,map_sum]
  exact Finset.sum_congr rfl fun _ ha => by rw [e.coroot _ (d.recursion.subset ha),map_smul]

#print axioms cascade
#print axioms degree
#print axioms rootOrder

end PhaseTwo.Manuscript.Forms.Match
