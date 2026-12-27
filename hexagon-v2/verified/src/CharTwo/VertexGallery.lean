import CharTwo.VertexGaussTrace

/-!
# A nonzero product of derivatives on a square-root section

We construct a gallery of chambers ending at the opposite chamber.
The resulting sequence of Gauss identities applies to every translate
of the highest section. Only after the last wall is crossed do we
choose the translate, so its final value at the identity is one.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data

open CharTwo.Lattice CharTwo.AffineGroup.Cartier
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P} {y : A}
    {g : G.Point K} {C : d.Chamber} {r : d.RootGroups}

def Chamber.Moved (C : d.Chamber) (g : G.Point K) : Prop :=
  ∃ w, F.Implements g⁻¹ w ∧ ∀ x, C.H x = d.height (w x)

omit [Infinite K] [CharP K 2] in
theorem Chamber.Moved.initial (hp : d.PositiveHeights) : (Chamber.initial hp).Moved 1 := by
  exact ⟨1,by rw [inv_one];exact Implements.one,fun _ => rfl⟩

omit [Infinite K] in
theorem Chamber.Moved.reflect (h : C.Moved g) (s : d.Signed)
    (ha : a ∈ d.roots) (q : d.Root a) : (C.reflect s ha).Moved (q.n*g) := by
  obtain ⟨w,hw,hH⟩ := h
  exact ⟨w * d.rootReflection a,by rw [mul_inv_rev,q.inv];exact hw.mul q.implements,
    fun x => hH (d.rootReflection a x)⟩

theorem Chamber.Moved.conjugate (m : C.Moved g) (h : r.RootSpaces) (ha : a ∈ C.R)
    (q : d.Root a) (t : K) : g⁻¹ * q.minus.u t * g ∈ F.Uminus := by
  obtain ⟨w,hw,hH⟩ := m
  have ht : d.height (w (-a)) < 0 := by
    rw [← hH,map_neg]
    exact neg_lt_zero.mpr (C.pos ha)
  have hn : w (-a) ≠ 0 := fun he => by rw [he,d.height_zero] at ht; exact lt_irrefl _ ht
  have hh := (q.minus.moved_scaled g⁻¹ hw).into F.minus h.support hn (by
    intro n hn'
    apply h.negative_generated
    change d.linearHeight _ < 0
    rw [map_zsmul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by omega) ht) t
  rw [q.minus.moved_at,inv_inv] at hh
  exact unipotents_conj (q.negative t) hh

theorem Chamber.Moved.fixed (m : C.Moved g) (h : r.RootSpaces) (ha : a ∈ C.R)
    (q : d.Root a) (hy : Lower F y) (t : K) :
    G.regularR (q.minus.u t) (G.regularR g y) = G.regularR g y := by
  have he : q.minus.u t * g = g * (g⁻¹ * q.minus.u t * g) := by
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  rw [← mul_apply_eq_comp,← map_mul,he,map_mul,mul_apply_eq_comp,hy _ (m.conjugate h ha q t)]

omit [CharP K 2] [Infinite K] in
theorem reflected_weight (s : d.Signed) (ha : a ∈ d.roots) (q : d.Root a)
    (hy : Eigen F (-C.total) y) : Eigen F (-(C.reflect s ha).total) (G.regularR q.n y) := by
  intro t
  obtain ⟨u,hu,he⟩ := q.implements t
  have ht : F.T.τ t * q.n = q.n * F.T.τ u := by
    rw [← hu,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  rw [← mul_apply_eq_comp,← map_mul,ht,map_mul,mul_apply_eq_comp,hy,map_smul,
    C.total_reflect,← map_neg,he]

namespace RootGroups

def E (r : d.RootGroups) (i : d.roots) : Module.End K A :=
  field G (r.root i.val i.property).plus.vector

def P (r : d.RootGroups) (l : List ↥d.roots) : Module.End K A :=
  (l.map r.E).prod

variable [Algebra.FiniteType K A]

theorem RootSpaces.cross (h : r.RootSpaces) (sep : G.separating) (m : C.Moved g)
    (w : C.Wall a) (hy : Eigen F (-C.total) (G.regularR g y)) (hl : Lower F y)
    {x : A} (hx : CellSquare F x (G.regularR g y)) :
    CellSquare F (r.E ⟨a,w.pos⟩ x) (G.regularR ((r.root _ w.pos).n*g) y) := by
  rw [map_mul,mul_apply_eq_comp]
  exact (r.root _ w.pos).gauss_derivative sep h w.pos hx hy w.paired (m.fixed h w.mem _ hl)

theorem RootSpaces.gallery (h : r.RootSpaces) (sep : G.separating) (hp : d.PositiveHeights)
    (hr : d.NoDouble) (n : ℕ) (m : C.Moved g) (hlen : C.rest.card ≤ n) :
    ∃ (z : G.Point K) (l : List ↥d.roots), l.Nodup ∧ l.toFinset = C.rest ∧
      ∀ (x y : A), Lower F y → Eigen F (-C.total) (G.regularR g y) →
        CellSquare F x (G.regularR g y) → CellSquare F (r.P l x) (G.regularR z y) := by
  induction n generalizing C g with
  | zero =>
    refine ⟨g,[],List.nodup_nil,?_,fun _ _ _ _ hxy => hxy⟩
    exact (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hlen)).symm
  | succ n ih =>
    by_cases hne : C.rest.Nonempty
    · obtain ⟨a,w⟩ := C.wall h.support.signed hp hr hne
      let i : d.roots := ⟨a,w.pos⟩
      have hi : i ∈ C.rest := (C.mem_rest i).mpr w.mem
      let q := r.root a w.pos
      have hs := w.step h.support.signed
      obtain ⟨z,l,hnd,hl,he⟩ := ih (m.reflect h.support.signed w.pos q) (by
        rw [hs]
        exact Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hi).trans_le hlen))
      rw [hs] at hl
      have hn : i ∉ l := by rw [← List.mem_toFinset,hl];exact Finset.notMem_erase _ _
      refine ⟨z,l ++ [i],List.nodup_append'.mpr ⟨hnd,by simp,List.disjoint_singleton.mpr hn⟩,?_,?_⟩
      · rw [List.toFinset_append,hl,Finset.union_comm]
        exact Finset.insert_erase hi
      intro x y hy hw hxy
      have he' : Eigen F (-(C.reflect h.support.signed w.pos).total) (G.regularR (q.n*g) y) := by
        rw [map_mul,mul_apply_eq_comp]
        exact reflected_weight _ _ q hw
      rw [P,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,mul_apply_eq_comp]
      exact he _ y hy he' (h.cross sep m w hw hy hxy)
    exact ⟨g,[],List.nodup_nil,(Finset.not_nonempty_iff_eq_empty.mp hne).symm,fun _ _ _ _ hxy => hxy⟩

theorem RootSpaces.full_gallery (h : r.RootSpaces) (sep : G.separating) (hp : d.PositiveHeights)
    (hr : d.NoDouble) :
    ∃ (z : G.Point K) (l : List ↥d.roots), l.Nodup ∧ l.toFinset = Finset.univ ∧
      ∀ (x y : A), y ∈ d.inducedSpace d.rootSum →
        CellSquare F x y → CellSquare F (r.P l x) (G.regularR z y) := by
  obtain ⟨z,l,hnd,hl,he⟩ := h.gallery sep hp hr _ (Chamber.Moved.initial hp) le_rfl
  rw [Chamber.initial_rest] at hl
  refine ⟨z,l,hnd,hl,fun x y hy hxy => ?_⟩
  obtain ⟨hw,hf⟩ := (induced_iff sep).mp hy
  exact he _ _ hf (by rw [map_one,one_apply_eq_self,Chamber.total,Chamber.initial_R];exact hw)
    (by rw [map_one,one_apply_eq_self];exact hxy)

end RootGroups

section
variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem SectionData.nonzero_trace (p : d.SectionData) (h : p.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (s : G.Smooth) :
    ∃ (x y : A) (l : List ↥d.roots), x ∈ d.inducedSpace d.rootSum ∧ y ∈ d.inducedSpace d.rootSum ∧
      p.parameters.upperChart y = p.parameters.upperChart x ^ 2 ∧
      l.Nodup ∧ l.toFinset = Finset.univ ∧ G.regular (p.parameters.P l x) 1 ^ 2 = 1 := by
  obtain ⟨z,l,hnd,hl,he⟩ := h.full_gallery p.separates p.positive hr
  obtain ⟨x,hx,hxy,hy⟩ := p.highestRho_square h hr hc s z
  have hm := d.inducedSpace_stable _ z _ (p.highestRho_mem h)
  refine ⟨x,_,l,hx,hm,hy,hnd,hl,?_⟩
  have hs : CellSquare F x (G.regularL z (p.highestRho h)) := by
    intro u hu
    rw [← Pi.pow_apply,← map_pow,hxy,map_mul,Pi.mul_apply,SectionData.highestRho,
      p.topSection_at_upper _ hu,one_mul]
  rw [he _ _ hm hs _ (unipotents_one F.plus),regular_right,regular_left,one_mul,
    inv_mul_cancel,SectionData.highestRho,p.topSection_one]

end
end CharTwo.AffineGroup.Flag.Data
