import PhaseTwo.ManuscriptEarlyKoszulComparison
import PhaseTwo.ManuscriptEarlyKoszulVectorCoeff

/-! # Descent through the matrix-valued splitting -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

variable {U V W : Slots I} {S T : RingParts K A I}
variable {J : Type} [Fintype J]

variable {σ : Expand S R J} {N : Parts S A} {M : Parts R A}
  {k : Arrow S U V}

variable {c : Scalar R S}

/-- The scalar map, followed by multiplication by a section, has
a compatible contraction restoring a fixed vector. -/
structure Transfer (P : Pairing c σ) (M : Parts R A) (N : Parts S A) where
  vec : Vector σ N M
  w : A
  mem {a : D I} {x : A} : x ∈ M a → w * c.hom x ∈ N a
  law {a : D I} {x : A} : x ∈ M a → ∀ j, vec.val (w * c.hom x) j = P.e j * x

namespace Transfer
variable {P : Pairing c σ} (L : Transfer P M N)

omit [Fintype I] in
theorem cycle {x : X.idx → A} (hx : x ∈ cycles f M a) :
    L.w • (c.hom ∘ x) ∈ cycles (c.mat f) N a := by
  obtain ⟨hx,he⟩ := cycles_iff.mp hx
  refine cycles_iff.mpr ⟨rows_iff.mpr (fun i => L.mem (rows_iff.mp hx i)),?_⟩
  rw [map_smul,c.act,he]
  funext i
  simp only [Pi.smul_apply,Function.comp_apply,Pi.zero_apply,map_zero,smul_zero]

omit [Fintype I] in
theorem contracted {x : X.idx → A} (hx : x ∈ rows M X a) :
    L.vec.map (L.w • (c.hom ∘ x)) = (diag R X P.mem).act A x := by
  funext b
  obtain ⟨i,j⟩ := b
  rw [diag_act]
  exact L.law (rows_iff.mp hx i) j

include L in
theorem at_of_at (hf : Stage R n f) (hk : Stage S n k) (h : At k N n r) :
    At f M n r := by
  obtain ⟨u,v,s,t,hu,hv,he⟩ := P.compare hf hk
  intro a ha x hx
  have hl := L.cycle hx
  have hh := h a ha (Arrow.cycle_map hu hl)
  have out := L.vec.trivial hk hv hh
  rw [L.vec.act u (cycles_iff.mp hl).1,L.contracted (cycles_iff.mp hx).1,
    ← Arrow.comp_act,← Arrow.comp_act,Arrow.assoc,he,Arrow.id_act] at out
  exact out

include L in
theorem linear (h : Linear N n r) (hs : ∀ j < n, Next S j) : Linear M n r := by
  intro j hj X Y f hf
  obtain ⟨U,V,k,hk⟩ := Next.exists (R := S) (n := j) (fun m hm => hs m (by omega))
  exact L.at_of_at hf hk (h _ hj k hk)

end Transfer

end
end PhaseTwo.Manuscript.Koszul
