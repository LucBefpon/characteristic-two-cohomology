import PhaseTwo.ManuscriptLinearTwoSides

/-! # Section 12, spanning the quotient by the printed equations -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


abbrev Pairs (n : ℕ) := List (Pair n)
def lhs (x : Pair n) := x.1.image e
def rhs (x : Pair n) := x.2.image f

structure Ordered (l : Pairs n) : Prop where
  sizes : ∀ x ∈ l, 0 < x.1.card ∧ x.1.card = x.2.card
  mixed : ∀ x ∈ l, Admissible (lhs x ∪ rhs x)
  left : (l.map lhs).Pairwise Before
  right : (l.map rhs).Pairwise Before

abbrev Standard (n : ℕ) := {l : Pairs n // Ordered l}
def product (X : Sq n R) (l : Pairs n) := (l.map fun x => minor X x.1 x.2).prod
def atTable (X : Sq n R) (l : Standard n) := product X l.val

variable [CharP R 2] {X : Sq n R} {P : AddSubgroup R} {w : Word n}

omit [CharP R 2] in
theorem encode_value (X : Sq n R) (l : Pairs n) :
    value (rect X) (l.map encode) = product X l := by
  simp [product,value,Function.comp_def,encode,rect_minor]

theorem represented (h : Worst (rect X) P w) : ∃ l : Pairs n, l.map encode = w := by
  refine ⟨w.map decode,?_⟩
  rw [List.map_map]
  apply List.map_congr_left (g := id) (l := w) _ |>.trans (List.map_id _)
  rintro ⟨I,H⟩ hi
  obtain ⟨Q,hQ⟩ := h.single hi
  exact support (fun hh => single_bad hQ (by rw [hh]; exact Q.zero_mem))

theorem ordered_of_worst (hr : Pf.MatrixRelations (polar X) 0) {l : Pairs n}
    (h : Worst (rect X) P (l.map encode)) : Ordered l := by
  obtain ⟨hl,hg⟩ := both_ordered h
  refine ⟨?_,?_,by rw [List.map_map] at hl; exact hl,by rw [List.map_map] at hg; exact hg⟩
  · intro x hx
    have hh := h.legal (encode x) (List.mem_map_of_mem hx)
    simpa only [Proper,encode,card_image_of_injective _ einj,card_image_of_injective _ finj] using hh
  intro x hx
  obtain ⟨_,hh⟩ := h.single (List.mem_map_of_mem (f := encode) hx)
  exact mixed_good hr hh

theorem straighten (hr : Pf.MatrixRelations (polar X) 0)
    (hP : ∀ t, atTable X t ∈ P) (hw : Legal w) : value (rect X) w ∈ P := by
  by_contra hn
  obtain ⟨v,hv⟩ := worst hw hn
  obtain ⟨l,rfl⟩ := represented hv
  apply hv.bad
  rw [encode_value]
  exact hP ⟨l,ordered_of_worst hr hv⟩

variable [Algebra K R] [CharP K 2]

theorem span (p : Poly n K →ₐ[K] R)
    (hp : ideal K n ≤ RingHom.ker p.toRingHom) (x : Poly n K) :
    p x ∈ Submodule.span K (Set.range (atTable ((glGenMatrix K n).map p))) := by
  let M := Submodule.span K (Set.range (atTable ((glGenMatrix K n).map p)))
  let Z := rect ((glGenMatrix K n).map p)
  have hr := relations (K := K) ((eval_ideal p.toRingHom).mp hp)
  have he (u) (hu : Legal u) : value Z u ∈ M :=
    straighten (P := M.toAddSubgroup) hr (fun v => Submodule.subset_span (Set.mem_range_self v)) hu
  suffices ∀ u, Legal u → p x * value Z u ∈ M by
    simpa only [value,List.map_nil,List.prod_nil,mul_one] using this [] (by simp [Legal])
  induction x using MvPolynomial.induction_on with
  | C c =>
    intro u hu
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,← Algebra.smul_def]
    exact M.smul_mem _ (he u hu)
  | add x y hx hy =>
    intro u hu
    rw [map_add,add_mul]
    exact M.add_mem (hx u hu) (hy u hu)
  | mul_X x a hx =>
    intro u hu
    obtain ⟨i,j⟩ := a
    have hh := hx (({e i},{f j})::u) ((legal_cons u).mpr ⟨by simp [Proper],hu⟩)
    rw [map_mul,mul_assoc]
    change p x * (((glGenMatrix K n).map p) i j * value Z u) ∈ M
    simpa only [value,List.map_cons,List.prod_cons,minor_singleton,Z,re] using hh

end
end PhaseTwo.ManuscriptLate.LinearCone
