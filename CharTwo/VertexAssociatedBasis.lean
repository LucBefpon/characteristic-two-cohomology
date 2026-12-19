import CharTwo.VertexAssociated

/-!
# Choosing lifts in both gradings

The simultaneous pure pieces span the associated graded vector space.
Choose a basis from them and lift each vector in its prescribed internal
degree and height. The resulting linear map commutes with all internal
projections and represents every pure height component.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer.Associated

open Regular
set_option autoImplicit false

variable {K C R : Type} [Field K] [CommRing C] [CommRing R]
    [Algebra K C] [Algebra K R] {HC : ℤ → C → Prop} {HR : ℤ → R → Prop}
    {J : Increasing K R} {m : ℤ} {x y : C} {a b : R}
    (A : Associated K J HC HR)

/-- The element a represents z at the indicated height. -/
def Rep (m : ℤ) (z : C) (a : R) : Prop :=
  ∃ ha : a ∈ J.space m, J.term m ⟨a,ha⟩ = A.equiv z

theorem zero (m : ℤ) : A.Rep m 0 0 :=
  ⟨(J.space m).zero_mem,(map_zero _).trans (map_zero _).symm⟩

variable {A}

theorem Rep.add (h : A.Rep m x a) (h' : A.Rep m y b) : A.Rep m (x+y) (a+b) := by
  obtain ⟨ha,he⟩ := h
  obtain ⟨hb,he'⟩ := h'
  refine ⟨(J.space m).add_mem ha hb,?_⟩
  change J.term m (⟨a,ha⟩ + ⟨b,hb⟩) = _
  rw [map_add,he,he',map_add]

theorem Rep.smul (h : A.Rep m x a) (k : K) : A.Rep m (k • x) (k • a) := by
  obtain ⟨ha,he⟩ := h
  refine ⟨(J.space m).smul_mem k ha,?_⟩
  change J.term m (k • ⟨a,ha⟩) = _
  rw [map_smul,he,map_smul]

theorem Rep.mul {n : ℤ} (h : A.Rep m x a) (h' : A.Rep n y b) : A.Rep (m+n) (x*y) (a*b) := by
  obtain ⟨ha,he⟩ := h
  obtain ⟨hb,he'⟩ := h'
  exact ⟨J.mul ha hb,by rw [map_mul,← he,← he',J.term_mul]⟩

theorem Rep.fixed {n : ℕ} (h : A.Rep n x a) : A.proj n x = x := by
  obtain ⟨ha,he⟩ := h
  apply A.equiv.injective
  rw [A.equiv_proj,← he,J.component_term]

theorem Rep.unique (h : A.Rep m x a) (h' : A.Rep m y a) : x = y := by
  obtain ⟨_,he⟩ := h
  obtain ⟨_,he'⟩ := h'
  exact A.equiv.injective (he.symm.trans he')

theorem Rep.zero_of_lower (h : A.Rep m x a) (ha : a ∈ J.space (m-1)) : x = 0 := by
  obtain ⟨_,he⟩ := h
  apply A.equiv.injective
  rw [← he,map_zero]
  exact (J.term_zero_iff _).mpr ha

variable (A) (G : Grading (algebraMap K C) HC) (L : Grading (algebraMap K R) HR)

def pureSet : Set C := {z | ∃ (n : ℕ) (q : ℤ), A.proj n z = z ∧ HC q z}

include G in
theorem pure_span : Submodule.span K A.pureSet = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro z
  obtain ⟨S,hS⟩ := G.decompose z
  rw [← hS]
  apply Submodule.sum_mem
  intro q _
  obtain ⟨T,hT⟩ := A.decompose (G.proj q z)
  rw [← hT]
  apply Submodule.sum_mem
  intro n _
  exact Submodule.subset_span ⟨n,q,(A.proj_orthogonal _ _ _).trans (ite_eq_left rfl),
    A.project G (G.homogeneous _ _) _⟩

/-- Height-compatible and internally graded linear lifts. -/
structure Choice (A : Associated K J HC HR) (G : Grading (algebraMap K C) HC)
    (L : Grading (algebraMap K R) HR) where
  lift : C →ₗ[K] R
  commute (q z) : lift (G.proj q z) = L.proj q (lift z)
  represent (n : ℕ) (z : C) : A.Rep n (A.proj n z) (lift (A.proj n z))

theorem choose : Nonempty (Choice A G L) := by
  classical
  obtain ⟨S,hs,ht,hi⟩ := exists_linearIndependent K A.pureSet
  have hspan : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : ↥S → C)) := by
    rw [Subtype.range_coe,ht,A.pure_span G]
  let e := Module.Basis.mk hi hspan
  have he (i : S) : e i ∈ A.pureSet := by
    rw [show e i = i.val from congrFun (Module.Basis.coe_mk hi hspan) i]
    exact hs i.property
  choose n q hπ hq using he
  have hx (i : S) : ∃ a, HR (q i) a ∧ A.Rep (n i) (e i) a := by
    obtain ⟨x,hx,h⟩ := (A.induced _ _).mp (hq i) (n i)
    rw [← A.equiv_proj,hπ] at h
    exact ⟨x.val,hx,x.property,h⟩
  choose a ha hr using hx
  let l := e.constr K a
  have hb (i : S) : l (e i) = a i := e.constr_basis K a i
  refine ⟨l,?_,?_⟩
  · intro p z
    have hz : z ∈ Submodule.span K (Set.range e) := by rw [e.span_eq];trivial
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      rw [G.on_pure (hq i),hb,L.on_pure (ha i)]
      split
      · exact hb i
      exact map_zero _
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | smul c z _ hz => rw [G.smul,map_smul,map_smul,L.smul,hz]
  intro m z
  have hz : z ∈ Submodule.span K (Set.range e) := by rw [e.span_eq];trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    have hp := A.proj_orthogonal m (n i) (e i)
    rw [hπ] at hp
    rw [hp]
    split
    · next h => subst m;rw [hb];exact hr i
    rw [map_zero]
    exact A.zero _
  | zero => rw [map_zero,map_zero];exact A.zero _
  | add _ _ _ _ hx hy => rw [map_add,map_add];exact hx.add hy
  | smul c z _ hz => rw [map_smul,map_smul];exact hz.smul c

end CharTwo.Vertex.Transfer.Associated
