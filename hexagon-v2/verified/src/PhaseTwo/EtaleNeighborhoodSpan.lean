import PhaseTwo.EtaleNeighborhoodCover

/-! # Equations of the form variable minus a polynomial in squares -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Etale PhaseTwo.Branch MvPolynomial
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] {f : R →ₐ[K] S} {u : S →ₐ[K] K}


theorem square_span [IsAlgClosed K] [CharP S 2] [Algebra.FiniteType K S]
    (h : Certificate f) (y : S) : Push.put 1 y ∈ imageSpan f 1 := by
  let M := imageSpan f 1
  let g := LinearMap.toSpanSingleton S (Push S 1) (Push.put 1 y)
  let I : Ideal S := LinearMap.ker (M.mkQ.comp g)
  have he (r : S) : r ∈ I ↔ r • Push.put 1 y ∈ M :=
    (Submodule.Quotient.mk_eq_zero M)
  suffices ht : I = ⊤ by
    have hh := (he 1).mp (I.eq_top_iff_one.mp ht)
    rwa [one_smul] at hh
  by_contra hn
  obtain ⟨Q,hQ,hIQ⟩ := Ideal.exists_le_maximal I hn
  obtain ⟨u,hu⟩ := Vertex.maximal_character K Q
  obtain ⟨d,hd,hm⟩ := (approx_of_jet (h.jet u)).near 1
  have hz : d ∈ RingHom.ker u := hu.symm ▸ hIQ ((he d).mpr (hm y))
  exact one_ne_zero (hd.symm.trans hz)

variable {n : ℕ}

def evenSub (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (fun i => X i ^ 2)

omit [Algebra K R] in
theorem square_even [CharP R 2] (p : MvPolynomial (Fin n) R) : p^2 ∈ (evenSub R n).range := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [C_eq_algebraMap,← map_pow]
    exact (evenSub R n).range.algebraMap_mem _
  | add p q hp hq =>
    rw [CharTwo.add_sq]
    exact (evenSub R n).range.add_mem hp hq
  | mul_X p i hp =>
    rw [mul_pow]
    exact (evenSub R n).range.mul_mem hp ⟨X i,aeval_X _ _⟩

theorem even_surjective [Algebra R S] [IsScalarTower K R S] [IsAlgClosed K]
    [CharP S 2] [CharP R 2] [Algebra.FiniteType K S]
    (h : Certificate (IsScalarTower.toAlgHom K R S)) (p : MvPolynomial (Fin n) R →ₐ[R] S)
    (hp : Function.Surjective p) : Function.Surjective (p.comp (evenSub R n)) := by
  let l := p.comp (evenSub R n)
  have he (a : S) : a^2 ∈ l.range := by
    obtain ⟨q,rfl⟩ := hp a
    obtain ⟨b,hb⟩ := square_even q
    exact ⟨b,(congrArg p hb).trans (map_pow p q 2)⟩
  have hs (x : Push S 1) (hx : x ∈ imageSpan (IsScalarTower.toAlgHom K R S) 1) :
      (Push.put 1).symm x ∈ l.range := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact l.range.algebraMap_mem a
    | zero => rw [map_zero]; exact l.range.zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact l.range.add_mem hx hy
    | smul a x _ hx => exact l.range.mul_mem (he a) hx
  exact fun y => hs _ (square_span h y)


end
end PhaseTwo.EtaleNeighborhood
