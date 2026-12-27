import AstraSprint.Levi

/-!
# Choosing an ambient Borel by two prescribed cocharacters

The first cocharacter will lie on the Levi walls. The second one specifies
the order on those walls. A final perturbation preserves all strict signs
and separates the finitely many auxiliary weights needed to construct the
Borel pair by contraction. The torus chart is unchanged.
-/

noncomputable section
namespace LeviCheck.Position
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data

set_option autoImplicit false

/-- On a finite set, integral pairings can implement lexicographic signs. -/
theorem lex_sign {r : ℕ} (S : Finset (Lattice r)) (v w : Lattice r) :
    ∃ z : Lattice r, ∀ a ∈ S,
      (Lattice.pair a z = 0 ↔ Lattice.pair a v = 0 ∧ Lattice.pair a w = 0) ∧
      (0 < Lattice.pair a z ↔ 0 < Lattice.pair a v ∨
        Lattice.pair a v = 0 ∧ 0 < Lattice.pair a w) := by
  obtain ⟨b,_,hbound⟩ := (insert 0 S).exists_max_image (fun x => |Lattice.pair x w|)
    ⟨0,Finset.mem_insert_self _ _⟩
  let N : ℤ := |Lattice.pair b w| + 1
  have hN : 0 < N := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  refine ⟨N • v + w,fun a ha => ?_⟩
  have hl := hbound a (Finset.mem_insert_of_mem ha)
  have habs : |Lattice.pair a w| < N := by unfold N; omega
  obtain ⟨hw₁,hw₂⟩ := abs_lt.mp habs
  rw [pair_add,local_pair_scale]
  rcases lt_trichotomy (Lattice.pair a v) 0 with h | h | h
  · have := mul_le_mul_of_nonneg_left (show Lattice.pair a v ≤ -1 by omega) hN.le
    rw [mul_neg_one] at this
    omega
  · rw [h,mul_zero]
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ Lattice.pair a v by omega) hN.le
    rw [mul_one] at this
    omega

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- A regular line realizing opposite Borel subgroups on the original torus. -/
structure Chamber (F : G.Flag) where
  line : F.Y
  regular : F.T.RegularLine line
  positive : G.Borel (F.T.half line)
  negative : G.Borel (F.T.half (-line))

/-- Keep the maximal torus, change the positive roots. -/
def Chamber.flag (C : Chamber F) : G.Flag :=
  ⟨F.rank,F.T,F.maximal,_,_,C.positive,C.negative,F.T.half_intersection C.line⟩

/-- The positive roots defined by the tangent space of the new Borel are
precisely the old signed roots pairing positively with the chosen line. -/
theorem Chamber.roots (C : Chamber F) (red : G.Reductive)
    (d : F.Data) (d' : C.flag.Data) (a : F.P) :
    a ∈ d'.roots ↔ a ∈ d.signedRoots ∧ 0 < Lattice.pair a C.line := by
  have same (x : F.P) : x ∈ d.signedRoots ↔ x ∈ d'.signedRoots := by
    exact (d.signed_roots red x).trans (d'.signed_roots red x).symm
  have pos (x : F.P) (hx : x ∈ d.signedRoots) (hp : 0 < Lattice.pair x C.line) :
      x ∈ d'.roots := by
    obtain ⟨hne,v,hv,hw⟩ := (d.signed_roots red _).mp hx
    let p := F.T.weightPath red hne hw
    refine (d'.positive _).mpr ⟨hne,v,?_,hv,hw⟩
    exact p.inside (fun t => F.T.rising_half C.line (p.rising hp t))
  refine ⟨fun ha => ⟨(same a).mpr (positive_signed ha),?_⟩,fun h => pos _ h.1 h.2⟩
  obtain ⟨hne,v,_,hv,hw⟩ := (d'.positive a).mp ha
  refine (lt_or_gt_of_ne (C.regular _ hne _ hv hw)).resolve_left fun hn => ?_
  have hm := pos (-a) ((same _).mpr (negative_signed ha)) (by rw [neg_pair]; omega)
  exact (d'.index_geometry red).1.signed.asymmetric ha hm

/-- Construct a genuine flag with any prescribed primary and secondary signs.
An unresolved tie is broken only on the remaining hyperplanes. -/
theorem ordered_chamber (red : G.Reductive) (d : F.Data) (v w : F.Y) :
    ∃ C : Chamber F, ∀ (d' : C.flag.Data) (a : F.P), a ∈ d.signedRoots →
      ((0 < Lattice.pair a v ∨ Lattice.pair a v = 0 ∧ 0 < Lattice.pair a w) →
        a ∈ d'.roots) ∧
      (a ∈ d'.roots → 0 ≤ Lattice.pair a v ∧
        (Lattice.pair a v = 0 → 0 ≤ Lattice.pair a w)) := by
  classical
  let := red.domain
  obtain ⟨V,_,_,π,D,hD⟩ := G.lineOrbit_exists
  let := hD.finite
  let s := F.T.split_regular hD.regular
  obtain ⟨S,hS⟩ := F.T.indices_finite s
  obtain ⟨u,hu,ho⟩ := F.T.regular_line_exists s
  obtain ⟨y,hy⟩ := lex_sign d.signedRoots v w
  let R := d.signedRoots ∪ ((S ×ˢ S).image fun p => p.1 - p.2)
  obtain ⟨z,hz⟩ := lex_sign R y u
  have hr : F.T.RegularLine z := by
    intro a ha x hx hw he
    have hmem := (d.signed_roots red _).mpr ⟨ha,x,hx,hw⟩
    exact hu _ ha _ hx hw (((hz a (Finset.mem_union_left _ hmem)).1.mp he).2)
  have hord : F.T.Orders s z := by
    intro i j x y' hx hy' he
    have hmem : i - j ∈ R := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_product.mpr ⟨hS i x hx,hS j y' hy'⟩,rfl⟩)
    have hh := ((hz _ hmem).1.mp (by rw [local_pair_diff,he,sub_self])).2
    rw [local_pair_diff] at hh
    exact ho _ _ _ _ hx hy' (sub_eq_zero.mp hh)
  have crit := F.T.structureCriteria red F.maximal
  let C : Chamber F := ⟨z,hr,F.T.half_borel s crit red hr hord hD,
    F.T.half_borel s crit red (F.T.reverse_regular hr) (F.T.reverse_orders s hord) hD⟩
  refine ⟨C,fun d' a ha => ?_⟩
  rw [C.roots red d]
  have h1 := hy a ha
  have h2 := hz a (Finset.mem_union_left _ ha)
  constructor
  · exact fun h => ⟨ha,h2.2.mpr (.inl (h1.2.mpr h))⟩
  · rintro ⟨_,hp⟩
    rcases h2.2.mp hp with h | ⟨h,_⟩
    · have := h1.2.mp h
      omega
    · have := h1.1.mp h
      omega

end LeviCheck.Position
end
