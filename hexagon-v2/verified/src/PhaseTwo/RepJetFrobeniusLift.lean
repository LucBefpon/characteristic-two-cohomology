import PhaseTwo.RepJetFrobenius

/-!
# Lifting through a square-zero thickening by relative Frobenius
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open _root_.PhaseTwo.Branch
open scoped TensorProduct
variable {T : Type} [CommRing T] [Algebra K T]
    {f : R →ₐ[K] S} {i : R →ₐ[K] T} {j : S →+* T} {h : T →ₐ[K] S} {u : S →ₐ[K] K}

variable [CharP K 2]

theorem jet_square_lift {D : Type} [CommRing D] [Algebra K D]
    (z : D →ₐ[K] K) (n : ℕ) (hz : (RingHom.ker z)^(n+1+1) = ⊥) :
    ∃ q : Jets z n →+* D, ∀ x, q (jet z n x) = x^2 := by
  let := z.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K D) 2 (by decide)
  have he (x : D) (hx : x ∈ (RingHom.ker z)^(n+1)) : frobenius D 2 x = 0 := by
    have hm : x*x ∈ (RingHom.ker z)^(n+1+1) := by
      rw [pow_succ _ (n+1)]
      exact Ideal.mul_mem_mul hx (Ideal.pow_le_self (by omega : n+1 ≠ 0) hx)
    rw [hz,Ideal.mem_bot] at hm
    exact (sq x).trans hm
  exact ⟨Ideal.Quotient.lift _ _ he,fun _ => rfl⟩

theorem FrobSquare.reverse_order (P : FrobSquare f i j h) (hh : JetAt h u) (n : ℕ) :
    ∀ (D : Type) [CommRing D] [Algebra K D] (z : D →ₐ[K] K),
    (RingHom.ker z)^(n+1) = ⊥ → ∀ a : R →ₐ[K] D, z.comp a = u.comp f →
      ∃! b : S →ₐ[K] D, z.comp b = u ∧ b.comp f = a := by
  induction n with
  | zero =>
    intro D _ _ z hz a ha
    rw [pow_one] at hz
    have hi : Function.Injective z := (RingHom.injective_iff_ker_eq_bot z).mpr hz
    let b := (Algebra.ofId K D).comp u
    have hb : z.comp b = u := by
      apply AlgHom.ext
      intro s
      exact (z.commutes _).trans (Algebra.algebraMap_self_apply _)
    refine ⟨b,⟨hb,?_⟩,?_⟩
    · apply AlgHom.ext
      intro r
      apply hi
      exact (DFunLike.congr_fun hb (f r)).trans (DFunLike.congr_fun ha r).symm
    intro c hc
    apply AlgHom.ext
    intro s
    exact hi (DFunLike.congr_fun (hc.1.trans hb.symm) s)
  | succ n ih =>
    intro D _ _ z hz a ha
    let p := jet z n
    let y := residue z n
    obtain ⟨d,⟨hd,hd'⟩,huni⟩ := ih _ y (residue_power z n) (p.comp a) ha
    obtain ⟨q,hq⟩ := jet_square_lift z n hz
    have eq (r) : q (d (f r)) = (a r)^2 := by
      rw [show d (f r) = p (a r) from DFunLike.congr_fun hd' r]
      exact hq _
    obtain ⟨w,hl,hr⟩ := P.lift a (q.comp d.toRingHom) eq
    have he : z.comp w = u.comp h := by
      apply P.ext
      · intro r
        rw [AlgHom.comp_apply,AlgHom.comp_apply,hl,P.left]
        exact DFunLike.congr_fun ha r
      intro s
      obtain ⟨x,hx⟩ := jet_surj z n (d s)
      rw [AlgHom.comp_apply,AlgHom.comp_apply,hr,P.right,map_pow]
      change z (q (d s)) = (u s)^2
      rw [← hx,hq,map_pow]
      apply congrArg (· ^ 2)
      exact (congrArg y hx).trans (DFunLike.congr_fun hd s)
    obtain ⟨c,⟨hc,hc'⟩,hunique⟩ := hh D z ⟨_,hz⟩ w he
    refine ⟨c,⟨hc,?_⟩,fun b hb => hunique b ⟨hb.1,?_⟩⟩
    · apply AlgHom.ext
      intro r
      rw [AlgHom.comp_apply,← P.left]
      exact (DFunLike.congr_fun hc' (i r)).trans (hl r)
    have hb' : p.comp b = d := huni _ ⟨hb.1,by rw [AlgHom.comp_assoc,hb.2]⟩
    apply P.ext
    · intro r
      rw [AlgHom.comp_apply,P.left,hl]
      exact DFunLike.congr_fun hb.2 r
    intro s
    rw [AlgHom.comp_apply,P.right,map_pow,hr]
    change (b s)^2 = q (d s)
    rw [← hb']
    exact (hq _).symm

theorem FrobSquare.reverse (P : FrobSquare f i j h) (hh : JetAt h u) : JetAt f u := by
  intro D _ _ z hz
  obtain ⟨n,hn⟩ := hz
  exact P.reverse_order hh n D z (by rw [pow_succ,hn,zero_mul]; rfl)


end PhaseTwo.Rep
