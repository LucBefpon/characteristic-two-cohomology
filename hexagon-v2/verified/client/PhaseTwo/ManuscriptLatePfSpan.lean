import PhaseTwo.ManuscriptLatePfRank

/-! # Proposition 12.1, spanning by admissible principal minors -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {m d w : ℕ} {M : AddSubgroup R} {z : R} {A B D I H U : Col n}
variable {alt : Bool} [CharP K 2] [CharP R 2]

omit [CharP K 2] in
theorem variable_column (φ : Polys K n →+* R) (a : SpVar n) :
    ∃ I : Col n, 0 < I.card ∧ φ (MvPolynomial.X a) =
      (extended ((spGenP K n).map φ) (fun i => φ (spGenV K n i))).atSet I := by
  cases a with
  | vec i =>
    exact ⟨{i},by simp,by rw [one_extended ((generic K n).map φ)]; rfl⟩
  | mat i j h =>
    refine ⟨{i,j},by simp,?_⟩
    rw [two_extended ((generic K n).map φ) _ h.ne,Matrix.map_apply]
    simp [spGenP,h]

theorem polynomial_span [Algebra K R] (p : Polys K n →ₐ[K] R)
    (hp : rankIdeal K n r alt ≤ RingHom.ker p.toRingHom) (x : Polys K n) :
    p x ∈ Submodule.span K (Set.range (productAt (r := r) (alt := alt)
      ((spGenP K n).map p) (fun i => p (spGenV K n i)))) := by
  let P := (spGenP K n).map p
  let v := fun i => p (spGenV K n i)
  let M := Submodule.span K (Set.range (productAt (r := r) (alt := alt) P v))
  have hc : Cuts r alt P v := (rank_test _).mp hp
  have he (L) (hl : Valid L) : valAt P v L ∈ M :=
    straighten (M := M.toAddSubgroup) hc
      (fun T ht => Submodule.subset_span (Set.mem_range_self (f := productAt _ _)
        (⟨T,ht⟩ : Tableau n r alt))) hl
  suffices ∀ L, Valid L → p x * valAt P v L ∈ M by
    simpa only [valAt,List.map_nil,List.prod_nil,mul_one] using this [] (by simp [Valid])
  induction x using MvPolynomial.induction_on with
  | C c =>
    intro L hl
    rw [MvPolynomial.C_eq_algebraMap,AlgHom.commutes,← Algebra.smul_def]
    exact M.smul_mem _ (he L hl)
  | add x y hx hy =>
    intro L hl
    rw [map_add,add_mul]
    exact M.add_mem (hx L hl) (hy L hl)
  | mul_X x a hx =>
    intro L hl
    obtain ⟨I,hi,hI⟩ := variable_column p.toRingHom a
    change p (MvPolynomial.X a) = (extended P v).atSet I at hI
    rw [map_mul,hI,mul_assoc,← val_cons]
    exact hx _ (valid_cons.mpr ⟨hi,hl⟩)

end
end PhaseTwo.ManuscriptLate.Pf
