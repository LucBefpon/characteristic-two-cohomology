import PhaseTwo.ManuscriptLateStraightenAcross

/-! # Proposition 12.1, spanning by admissible pairs of columns

Each entry is a minor of size one. The maximal counterexample argument
therefore applies to arbitrary polynomials in the matrix entries.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
variable {I H J U V L : Col n}
variable {Z : Matrix (Letter n) (Letter n) R} {P : AddSubgroup R} {w : Word n}
open CharTwo.AffineGroup.Representation
variable [CharP R 2]

theorem Worst.ordered (h : Worst Z P w) (hs : Z.transpose = Z) :
    (columns w).IsChain Before := by
  induction w generalizing P with
  | nil => simp [columns]
  | cons x l ih =>
    obtain ⟨Q,hQ⟩ := h.single (List.mem_cons_self)
    have he := inside hs hQ
    cases l with
    | nil => simpa [columns] using he
    | cons y l =>
      obtain ⟨Q',hQ'⟩ := Worst.focus (u := [x,y]) (p := []) (q := l) (Z := Z) (P := P)
        (by simpa using h)
      obtain ⟨Q'',hQ''⟩ := Worst.focus (u := y::l) (p := [x]) (q := []) (Z := Z) (P := P)
        (by simpa using h)
      change (x.1::x.2::y.1::y.2::columns l).IsChain Before
      exact List.isChain_cons_cons.mpr ⟨he,List.isChain_cons_cons.mpr ⟨across hs hQ',ih hQ''⟩⟩

theorem straighten (hs : Z.transpose = Z) (hz : Z * sympJ R n * Z = 0) (hr : Cut r Z)
    (hP : ∀ v, Standard r v → value Z v ∈ P) (hw : Legal w) : value Z w ∈ P := by
  by_contra hn
  obtain ⟨v,hv⟩ := worst hw hn
  exact hv.bad (hP v ⟨hv.legal,hv.good hs (by rw [hs,hz]) hr,
    List.isChain_iff_pairwise.mp (hv.ordered hs)⟩)

abbrev Tableau (n r : ℕ) := {v : Word n // Standard r v}

def productAt (Z : Matrix (Letter n) (Letter n) R) (t : Tableau n r) : R := value Z t.val

variable [Algebra K R]

theorem polynomial_span (p : MatPoly (Letter n) K →ₐ[K] R)
    (hp : rankIdeal K n r ≤ RingHom.ker p) (x : MatPoly (Letter n) K) :
    p x ∈ Submodule.span K (Set.range (productAt (r := r) (Symplectic.value p))) := by
  let M := Submodule.span K (Set.range (productAt (r := r) (Symplectic.value p)))
  obtain ⟨hs,hz,hr⟩ := (rank_test p).mp hp
  have he (u) (hu : Legal u) : value (Symplectic.value p) u ∈ M :=
    straighten (P := M.toAddSubgroup) hs hz hr
      (fun v hv => Submodule.subset_span (Set.mem_range_self (f := productAt _)
        (⟨v,hv⟩ : Tableau n r))) hu
  suffices ∀ u, Legal u → p x * value (Symplectic.value p) u ∈ M by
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
    have hh := hx (({i},{j})::u) ((legal_cons u).mpr ⟨by simp [Proper],hu⟩)
    rw [map_mul,mul_assoc]
    change p x * (Symplectic.value p i j * value (Symplectic.value p) u) ∈ M
    simpa only [value,List.map_cons,List.prod_cons,minor_singleton] using hh

end
end PhaseTwo.ManuscriptLate.Minors
