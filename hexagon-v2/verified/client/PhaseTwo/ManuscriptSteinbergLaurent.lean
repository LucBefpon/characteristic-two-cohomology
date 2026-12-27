import PhaseTwo.ManuscriptSteinbergMoments

/-! # Extending descended Laurent coefficients to all functions -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open _root_.PhaseTwo.SplitOpen _root_.PhaseTwo.SplitField
open scoped TensorProduct
namespace Rational

variable {L : Type} [Field L] [Algebra K L] {Y : (G.extendField L).Flag} {D : Y.Data}

theorem all [Algebra.FiniteType K A] (E : IntermediateField K L) {S : Finset A}
    (hS : Algebra.adjoin K (S : Set A) = ⊤) (hx : ∀ a ∈ S, DefinedOn Y a E) (a : A) :
    DefinedOn Y a E := by
  have hr (b : A) (hb : b ∈ S) : Realized E Y b :=
    realize (hx b hb) (fun z hz => ⟨⟨z,hz⟩,rfl⟩)
  obtain ⟨q,hq⟩ := realize_all hS hr a
  refine ⟨q.coeff.support,fun i => (q.coeff i : L),fun i _ => (q.coeff i).property,fun t => ?_⟩
  rw [← hq,SplitMap.eval,AddMonoidAlgebra.lift_apply,Finsupp.sum]
  rfl

variable [IsAlgClosed L] [Algebra.FiniteType K A] [Algebra.IsAlgebraic K L]

omit [IsAlgClosed L] in
theorem pure (p : ℕ) [Fact p.Prime] [CharP K p] (x : L) :
    ∃ n : ℕ, x ^ (p ^ n : ℕ) ∈ separableClosure K L := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (separableClosure K L)) p
    (Fact.out : p.Prime).ne_zero
  obtain ⟨n,k,hk⟩ := IsPurelyInseparable.pow_mem (separableClosure K L) p x
  exact ⟨n,hk ▸ k.property⟩

theorem moved (p : ℕ) [Fact p.Prime] [CharP K p] [IsDomain (L ⊗[K] A)]
    (g : Geometry D) (hd : ∀ a : L ⊗[K] A, a ≠ 0 →
      ∃ x : (G.extendField L).Point L, x.eval a ≠ 0 ∧
        ∀ (n : ℕ) (b : A), (x^n).eval (1 ⊗ₜ[K] b) ∈ separableClosure K L) :
    ∃ y : (G.extendField L).Point L,
      ∀ a, DefinedOn ((Isomorphism.inner y).moveFlag Y) a (separableClosure K L) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  choose s v hv using (fun a : A => expansion Y (1 ⊗ₜ[K] a))
  obtain ⟨z,hz,ho⟩ := exists_moved g (S.biUnion s)
  obtain ⟨x,hx,hy⟩ := hd z hz
  obtain ⟨y,t,he,_,hi⟩ := ho x hx
  let P := (Isomorphism.inner y).moveFlag Y
  have he' : x = P.T.τ t := by
    change x = (conjugate y).point (Y.T.τ t)
    rw [conjugate_at,he]
  refine ⟨y,all _ hS (fun a ha => ⟨s a,fun i => y.eval (v a i),?_,hv a y⟩)⟩
  apply moments (separableClosure K L) p (pure p) (α := fun i => (character i t : L))
    (hi.mono (show (↑(s a) : Set Y.P) ⊆ ↑(S.biUnion s) from
      fun _ hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩))
  intro n
  have hk := hy n a
  rw [he',← map_pow,show (P.T.τ _).eval _ = _ from hv a y (t^n)] at hk
  simpa only [character_power] using hk


end Rational

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
