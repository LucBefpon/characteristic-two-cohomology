import PhaseTwo.ManuscriptIntervalChange

/-! # Corollary 9.4. Keeping the ordinary Lie maps throughout the induction -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open CharTwo CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.Chart
open PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

variable {K A B S T U V : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T} {r : U →ₐ[K] V}
    {f : A →ₐ[K] U} {g : B →ₐ[K] V} {j : S →ₐ[K] U} {k : T →ₐ[K] V}
    {x : B →ₐ[K] K} {y : T →ₐ[K] K} {v : V →ₐ[K] K}

open MvPolynomial
variable {m n : ℕ}

/-- A compatible square, with both horizontal maps étale at the chosen marks. -/
def Square (p : A →ₐ[K] B) (q : S →ₐ[K] T) (x : B →ₐ[K] K) (y : T →ₐ[K] K) : Prop :=
  ∃ (f : A →ₐ[K] S) (g : B →ₐ[K] T), g.comp p = q.comp f ∧
    JetAt f (y.comp q) ∧ JetAt g y ∧ y.comp g = x

theorem Square.trans (h : Square p q x y) (h' : Square q r y v) : Square p r x v := by
  obtain ⟨a,b,he,ha,hb,hx⟩ := h
  obtain ⟨c,d,he',hc,hd,hy⟩ := h'
  have hh : (v.comp r).comp c = y.comp q := by
    rw [AlgHom.comp_assoc,← he',← AlgHom.comp_assoc,hy]
  exact ⟨c.comp a,d.comp b,by rw [AlgHom.comp_assoc,he,← AlgHom.comp_assoc,he',AlgHom.comp_assoc],
    hc.comp (by rwa [hh]),hd.comp (by rwa [hy]),by rw [← AlgHom.comp_assoc,hy,hx]⟩

theorem Square.equiv (a : A ≃ₐ[K] S) (b : B ≃ₐ[K] T)
    (he : b.toAlgHom.comp p = q.comp a.toAlgHom) (hy : y.comp b.toAlgHom = x) :
    Square p q x y :=
  ⟨_,_,he,JetAt.of_equiv a _,JetAt.of_equiv b _,hy⟩

theorem Square.inverse (a : A ≃ₐ[K] S) (b : B ≃ₐ[K] T)
    (he : b.toAlgHom.comp p = q.comp a.toAlgHom) (hy : y.comp b.toAlgHom = x) :
    Square q p y x := by
  refine .equiv a.symm b.symm (AlgHom.ext fun t => ?_) ?_
  · obtain ⟨u,rfl⟩ := a.surjective t
    change b.symm (q (a u)) = p (a.symm (a u))
    rw [a.symm_apply_apply,show q (a u) = b (p u) from (DFunLike.congr_fun he u).symm,
      b.symm_apply_apply]
  rw [← hy]
  exact AlgHom.ext fun t => congrArg y (b.apply_symm_apply t)

theorem Square.affine (h : Square p q x y) (n : ℕ) :
    Square (mapAlgHom p) (mapAlgHom q) (origin x n) (origin y n) := by
  obtain ⟨a,b,he,ha,hb,hx⟩ := h
  refine ⟨mapAlgHom a,mapAlgHom b,?_,?_,?_,?_⟩
  · apply poly_ext
    · intro t
      simp only [AlgHom.comp_apply,mapAlgHom_apply,map_C]
      exact congrArg C (DFunLike.congr_fun he t)
    intro i
    simp only [AlgHom.comp_apply,mapAlgHom_apply,map_X]
  · rw [Rep.origin_map]
    apply poly_map_jet
    rwa [show (origin (y.comp q) n).comp (constants K (Fin n) S) = y.comp q from
      AlgHom.ext fun t => origin_C (y.comp q) n t]
  · apply poly_map_jet
    rwa [show (origin y n).comp (constants K (Fin n) T) = y from
      AlgHom.ext fun t => origin_C y n t]
  rw [Rep.origin_map,hx]

def PolynomialSquare (p : A →ₐ[K] B) (q : S →ₐ[K] T)
    (x : B →ₐ[K] K) (y : T →ₐ[K] K) (n : ℕ) : Prop :=
  Square p (mapAlgHom q) x (origin y n)

theorem PolynomialSquare.restricts [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K S] [Algebra.FiniteType K T]
    (h : PolynomialSquare p q x y n) (hp : Function.Surjective p)
    (hq : Function.Surjective q) : Restricts p q x y n := by
  let := poly_type K (Fin n) S
  let := poly_type K (Fin n) T
  obtain ⟨a,b,he,ha,hb,hx⟩ := h
  have hs : Function.Surjective (mapAlgHom (σ := Fin n) q) := map_surjective q.toRingHom hq
  exact diagram hp hs hs (.equiv AlgEquiv.refl) (.equiv AlgEquiv.refl) he rfl ha hb hx rfl

end
end PhaseTwo.ManuscriptInterval
