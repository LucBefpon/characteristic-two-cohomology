import PhaseTwo.OrbitRows

/-!
# Costandard factors of the orbit filtration

Take the inverse images of the successive partial sums of each finite
height row. A single section in the face algebra gives a preimage for
every vector of the indicated induced module.
-/
namespace PhaseTwo.Orbit.Rows
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag}
    {d : F.Data} {J : Finset F.P} {Y : G.AlgebraAction C} (r : Rows d J Y)

def slot (m : ℤ) (i : face d J) : d.W Y.rep m →ₗ[K] d.nabla i.val :=
  ((cartanFaceFamily d J).component i).comp
    (r.equiv.toLinearMap.comp ((d.heightFiltration Y).term m))

theorem slot_apply (m : ℤ) (i : face d J) (x : d.W Y.rep m) :
    (r.slot m i x).val = (r.equiv (d.leading Y m x.val x.property)).val.coeff i := rfl

def stage (m : ℤ) (S : Finset (face d J)) : Submodule K C where
  carrier := {x | ∃ hx : x ∈ d.W Y.rep m, ∀ i ∉ S, r.slot m i ⟨x,hx⟩ = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun i _ => map_zero (r.slot m i)⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    refine ⟨Submodule.add_mem _ hx hy,fun i hi => ?_⟩
    exact (map_add (r.slot m i) ⟨x,hx⟩ ⟨y,hy⟩).trans (by rw [h i hi,k i hi,add_zero])
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    refine ⟨Submodule.smul_mem _ a hx,fun i hi => ?_⟩
    exact (map_smul (r.slot m i) a ⟨x,hx⟩).trans (by rw [h i hi,smul_zero])

theorem stable (m : ℤ) (S : Finset (face d J)) (g : G.Point K) (x : C)
    (hx : x ∈ r.stage m S) : Y.act g x ∈ r.stage m S := by
  obtain ⟨hx,h⟩ := hx
  refine ⟨d.W_act Y hx g,fun i hi => Subtype.ext (funext fun y => ?_)⟩
  exact (r.action m x hx g i y).trans
    (congrFun (congrArg Subtype.val (h i hi)) (g⁻¹*y))

theorem empty (m : ℤ) : r.stage m ∅ = d.W Y.rep (m-1) := by
  ext x
  constructor
  · rintro ⟨h,hx⟩
    apply ((d.heightFiltration Y).term_zero_iff ⟨x,h⟩).mp
    apply r.equiv.injective
    rw [map_zero]
    apply Indexed.ext
    intro i
    exact congrArg Subtype.val (hx i (Finset.notMem_empty i))
  intro h
  have hx := d.W_mono Y.rep (by omega : m-1 ≤ m) h
  have he := ((d.heightFiltration Y).term_zero_iff ⟨x,hx⟩).mpr h
  refine ⟨hx,fun i _ => ?_⟩
  change (cartanFaceFamily d J).component i (r.equiv ((d.heightFiltration Y).term m ⟨x,hx⟩)) = _
  rw [he,map_zero,map_zero]
  rfl

theorem full (e : d.Expansion) (m : ℤ) : r.stage m (faceHeightRow e J m) = d.W Y.rep m := by
  ext x
  constructor
  · exact fun h => h.choose
  intro hx
  have hh := (r.height m (d.leading Y m x hx)).mpr ⟨⟨x,hx⟩,rfl⟩
  exact ⟨hx,fun i hi => Subtype.ext (hh i (fun he => hi (mem_faceHeightRow.mpr he)))⟩

def entry (m : ℤ) (S : Finset (face d J)) (i : face d J) :
    r.stage m S →ₗ[K] d.nabla i.val :=
  (r.slot m i).comp (Submodule.inclusion (fun _ h => h.choose))

theorem entry_surj {m : ℤ} {S : Finset (face d J)} {i : face d J}
    (hm : d.height i.val = m) (hi : i ∈ S) :
    Function.Surjective (r.entry m S i) := by
  intro a
  let E := cartanFaceFamily d J
  let b : cartanFace d J := E.incl i a
  have h : faceHeightPart d J m b := by
    intro j hj
    exact congrArg Subtype.val (E.component_other (show j ≠ i from fun e => hj (e ▸ hm)) a)
  have hg : r.equiv.symm b ∈ (d.heightFiltration Y).grade m := by
    rw [← r.height,AlgEquiv.apply_symm_apply]
    exact h
  obtain ⟨x,hx⟩ := hg
  have hc (j : face d J) : r.slot m j x = E.component j b := by
    change E.component j (r.equiv ((d.heightFiltration Y).term m x)) = _
    rw [hx,AlgEquiv.apply_symm_apply]
  have hs : x.val ∈ r.stage m S :=
    ⟨x.property,fun j hj => (hc j).trans
      (E.component_other (show j ≠ i from fun e => hj (e ▸ hi)) a)⟩
  exact ⟨⟨x.val,hs⟩,(hc i).trans (E.component_incl i a)⟩

theorem step (m : ℤ) (S : Finset (face d J)) (i : face d J)
    (hi : i ∉ S) (hm : d.height i.val = m) :
    d.GoodStep Y (r.stage m S) (r.stage m (insert i S)) := by
  refine ⟨?_,r.stable _ _,Or.inr ⟨i.val,(faceToΛ d J i).property.2,
    r.entry _ _ i,r.entry_surj hm (Finset.mem_insert_self _ _),?_,?_⟩⟩
  · rintro x ⟨hx,h⟩
    exact ⟨hx,fun j hj => h j (fun hj' => hj (Finset.mem_insert_of_mem hj'))⟩
  · intro x
    obtain ⟨hx,h⟩ := x.property
    constructor
    · intro hz
      refine ⟨hx,fun j hj => ?_⟩
      by_cases e : j = i
      · subst j
        exact hz
      exact h j (by simp only [Finset.mem_insert,not_or];exact ⟨e,hj⟩)
    rintro ⟨_,h'⟩
    exact h' i hi
  intro g x
  exact Subtype.ext (funext (r.action m x.val x.property.choose g i))

include r in
theorem rowChain (e : d.Expansion) (m : ℤ) :
    CharTwo.Chain (d.GoodStep Y) (d.W Y.rep (m-1)) (d.W Y.rep m) := by
  suffices h : ∀ S ⊆ faceHeightRow e J m,
      CharTwo.Chain (d.GoodStep Y) (r.stage m ∅) (r.stage m S) by
    rw [← r.empty,← r.full e m]
    exact h _ (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => CharTwo.Chain.refl _
  | insert i S hi ih =>
    intro hs
    exact (ih (fun _ hj => hs (Finset.mem_insert_of_mem hj))).snoc
      (r.step m S i hi (mem_faceHeightRow.mp (hs (Finset.mem_insert_self _ _))))

include r in
theorem good (e : d.Expansion) : Nonempty (d.GoodFiltration Y) := by
  let L (n : ℕ) := d.W Y.rep ((n : ℤ)-1)
  have hl (n : ℕ) : CharTwo.Chain (d.GoodStep Y) (L n) (L (n+1)) := by
    dsimp only [L]
    rw [show (((n+1 : ℕ) : ℤ)-1) = n by omega]
    exact r.rowChain e n
  obtain ⟨f,h₀,hf,hr⟩ := CharTwo.Chain.join L hl
    (fun _ => ⟨le_rfl,fun g _ hx => d.W_act Y hx g,Or.inl rfl⟩)
  have bot : f 0 = ⊥ := h₀.trans (by simpa only [L,Nat.cast_zero,zero_sub] using r.bottom)
  have hs : ∀ n (g : G.Point K), ∀ x ∈ f n, Y.act g x ∈ f n := by
    intro n
    cases n with
    | zero =>
      rw [bot]
      exact fun _ _ hx => by rw [(Submodule.mem_bot K).mp hx,map_zero]; exact Submodule.zero_mem _
    | succ n => exact (hf n).2.choose
  refine ⟨⟨f,bot,monotone_nat_of_le_succ (fun n => (hf n).1),fun x => ?_,hs,
    fun n => (hf n).2.choose_spec⟩⟩
  obtain ⟨m,hm⟩ := d.W_exhaustive Y.rep x
  obtain ⟨j,hj⟩ := hr (m.toNat+1)
  exact ⟨j,hj ▸ (show x ∈ L (m.toNat+1) from d.W_mono Y.rep (by omega) hm)⟩

end
end PhaseTwo.Orbit.Rows
