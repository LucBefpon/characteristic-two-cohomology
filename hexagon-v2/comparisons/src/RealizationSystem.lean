import RealizationFinite

/-! # A finite operator system with the full source character lattice

The only inputs will be the original root data and the target field.
In particular, the simple coroot coordinates need not have a dual basis.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Type}
  {L M : Type} [Field L] [AddCommGroup M] [Module L M]

def PureWeight {r : ℕ} (D : (Lattice r → L) → Module.End L M) (a : Lattice r) (x : M) : Prop :=
  ∀ f, D f x = f a • x

structure Operators (d : F.Data) (L M : Type) [Field L] [AddCommGroup M] [Module L M] where
  D : (F.P → L) → Module.End L M
  rise : Node d → Module.End L M
  fall : Node d → Module.End L M
  generate : ∀ S : Submodule L M, (∀ a x, PureWeight D a x → x ∈ S) → S = ⊤
  full : ∀ i : Fin F.rank, ∃ (a : F.P) (x y : M), x ≠ 0 ∧ y ≠ 0 ∧
    PureWeight D a x ∧ PureWeight D (a+unitVector i) y
  higher : ∀ i a x, PureWeight D a x → PureWeight D (a+i.val) (rise i x)
  lower : ∀ i a x, PureWeight D a x → PureWeight D (a-i.val) (fall i x)
  cross : ∀ i j, br (rise i) (fall j) =
    if i = j then D (fun a => (Lattice.pair a (d.coroot i.val) : L)) else 0
  nil_rise : ∀ i, IsNilpotent (rise i)
  nil_fall : ∀ i, IsNilpotent (fall i)

theorem nil_restrict {T : Module.End L M} {N : Submodule L M} [Module.Finite L N]
    (h : ∀ ⦃x⦄, x ∈ N → T x ∈ N) (hk : ∀ x ∈ N, Killed T x) :
    IsNilpotent (T.restrict h) := by
  classical
  let b := Module.finBasis L N
  choose n hn using fun i => hk _ (b i).property
  let k := ∑ i, n i
  refine ⟨k,b.ext fun i => Subtype.ext ?_⟩
  have he (p : ℕ) : ((T.restrict h ^ p) (b i)).val = (T^p) (b i).val := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      exact congrArg T ih
  have hle : n i ≤ k := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [he,← Nat.sub_add_cancel hle,pow_add,mul_apply_eq_comp,hn,map_zero]
  rfl

variable (d) (μ : J → F.P) (L)

def weightOp (f : F.P → L) : Module.End L (cyclic d μ L) :=
  (diag μ f).restrict fun _ h => cyclic_diag f h

theorem pure_cyclic (a : F.P) (x : cyclic d μ L) :
    PureWeight (weightOp d L μ) a x ↔ Graded μ a x.val :=
  ⟨fun h f => congrArg Subtype.val (h f),fun h f => Subtype.ext (h f)⟩

theorem generated_cyclic (S : Submodule L (cyclic d μ L))
    (h : ∀ a x, PureWeight (weightOp d L μ) a x → x ∈ S) : S = ⊤ := by
  have he : cyclic d μ L ≤ S.map (cyclic d μ L).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨k,w⟩,rfl⟩
    let x : cyclic d μ L := ⟨_,monomial_mem μ k w⟩
    exact ⟨x,h _ _ ((pure_cyclic d L μ _ x).mpr (monomial_graded μ _ _)),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := he x.property
  exact (show y = x from Subtype.ext he) ▸ hy

theorem operator_system [Infinite K] [CharZero L] [Fintype J]
    (hs : d.RootSupport) (hd : d.NoDouble)
    (hm : ∀ k, d.Dominant (μ k)) (hu : ∀ i : Fin F.rank, ∃ k l, μ l = μ k + unitVector i) :
    Nonempty (Operators d L (cyclic d μ L)) := by
  let := cyclicFinite L hs hd hm
  refine ⟨⟨weightOp d L μ,fun i => (up i).restrict fun _ h => cyclic_up i h,
    fun i => (down μ i).restrict fun _ h => cyclic_down i h,
    generated_cyclic d L μ,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    obtain ⟨k,l,hl⟩ := hu i
    let x (p : J) : cyclic d μ L := ⟨seed p,monomial_mem μ p []⟩
    have hn (p : J) : x p ≠ 0 := fun hz => seed_ne p (congrArg Subtype.val hz)
    refine ⟨μ k,x k,x l,hn k,hn l,(pure_cyclic _ _ _ _ _).mpr (seed_graded μ k),?_⟩
    rw [← hl]
    exact (pure_cyclic _ _ _ _ _).mpr (seed_graded μ l)
  · intro i a x h
    exact (pure_cyclic _ _ _ _ _).mpr (((pure_cyclic _ _ _ _ _).mp h).up i)
  · intro i a x h
    exact (pure_cyclic _ _ _ _ _).mpr (((pure_cyclic _ _ _ _ _).mp h).down i)
  · intro i j
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change br (up i) (down μ j) x.val = _
    rw [up_down]
    split
    · subst j;rfl
    rfl
  · intro i;exact nil_restrict _ (fun _ h => killed_up i h)
  intro i
  exact nil_restrict _ (fun _ h => killed_down hs hm i h)

#print axioms operator_system
end PhaseTwo.Manuscript.Forms.Construction
