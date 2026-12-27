import PhaseTwo.ManuscriptLateOrthogonalInitial

/-! # Theorem 12.6, two neighboring long coroot directions -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.AffineGroup
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A]

def two (K : Type) [Field K] (i j : Fin n) (k : Fin n) : K :=
  (if k = i then 1 else 0) + (if k = j then 1 else 0)

structure Diagonal (N : Form n K) (i j : Fin n) : Prop where
  off : ∀ a b, a ≠ b → N a b = 0
  diag : ∀ k, N (f k) (f k) = two K i j k

variable {N P : Form n K} {i j k : Fin n}

omit [CharP K 2] in
theorem Diagonal.value (h : Diagonal N i j) (hij : i < j) :
    contraction (leading N) = 1 := by
  have ht (a b : Fin n) (hab : a < b) :
      term (leading N) a b = two K i j a * two K i j b := by
    unfold term leading
    rw [mate_e,mate_e,mate_f,h.diag,h.diag,
      h.off (e b) (f a) (by simp [e,f]),
      h.off (f b) (f a) (fun he => hab.ne' (congrArg Prod.fst he)),
      zero_mul,zero_mul,add_zero,add_zero]
  unfold contraction
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hij,ht i j hij]
      simp [two,hij.ne,hij.ne']
    · intro b _ hb
      split
      · next hlt => rw [ht i b hlt]; simp [two,hb,hlt.ne']
      rfl
    simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    split
    · next hlt =>
        rw [ht a b hlt]
        by_cases haj : a = j
        · subst a
          simp [two,(hij.trans hlt).ne',hlt.ne']
        simp [two,ha,haj]
    rfl
  simp

theorem Diagonal.adjacent (h : Diagonal N i j) (h' : Diagonal P j k) :
    Diagonal (N+P) i k := by
  constructor
  · intro a b hab
    rw [Pi.add_apply,Pi.add_apply,h.off _ _ hab,h'.off _ _ hab,add_zero]
  intro a
  rw [Pi.add_apply,Pi.add_apply,h.diag,h'.diag]
  unfold two
  rw [← add_assoc,add_assoc _ (if a = j then 1 else 0) (if a = j then 1 else 0),
    CharTwo.add_self_eq_zero,add_zero]

theorem obstruction [IsAlgClosed K] (red : G.Reductive) (Z : Form n A) (w : Space n A)
    (h : ∀ a b, G.ε (Z a b) = 0) (hw : ∀ a, G.ε (w a) = 0)
    (hz : ∀ g : G.Point K, g^2 = 1 → g.eval (contraction (corrected Z w)) = 0)
    {r : ℕ} (T : G.Torus r) {x y : G.lie} (hx : x ∈ subgroupLie T.τ.range)
    (hy : y ∈ subgroupLie T.τ.range)
    (hij : i < j) (hjk : j < k) (hu : Diagonal (jet Z x) i j) (hv : Diagonal (jet Z y) j k) :
    ¬ IsReduced (A ⧸ Inversion.equations G.σ) := by
  intro hr
  have he := polarization red hr Z w h hw hz T hx hy
  have ha : jet Z (x+y) = jet Z x + jet Z y := rfl
  rw [ha,(hu.adjacent hv).value (hij.trans hjk),hu.value hij,hv.value hjk,
    CharTwo.add_self_eq_zero] at he
  exact one_ne_zero he

end
end PhaseTwo.ManuscriptLate.Orthogonal
