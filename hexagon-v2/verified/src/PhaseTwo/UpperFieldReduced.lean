import PhaseTwo.EtaleNil
import CharTwo.SmoothDomain

/-! # Square-zero lifting and reducedness of affine coordinate algebras -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]

def Lifting (K B : Type) [Field K] [CommRing B] [Algebra K B] : Prop :=
  ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S],
    ∀ p : R →ₐ[K] S, Function.Surjective p →
    (∀ x y, p x = 0 → p y = 0 → x*y = 0) →
    ∀ x : B →ₐ[K] S, ∃ y : B →ₐ[K] R, p.comp y = x

variable (h : Lifting K B)
include h

theorem thick_lift (n : ℕ) :
    ∀ {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S],
      ∀ p : R →ₐ[K] S, Function.Surjective p → (RingHom.ker p)^(n+1) = ⊥ →
      ∀ x : B →ₐ[K] S, ∃ y : B →ₐ[K] R, p.comp y = x := by
  induction n with
  | zero =>
    intro R S _ _ _ _ p hp hn x
    apply h p hp _ x
    intro a b ha _
    rw [pow_one] at hn
    have ha' : a ∈ RingHom.ker p := ha
    rw [hn,Ideal.mem_bot] at ha'
    rw [ha',zero_mul]
  | succ n ih =>
    intro R S _ _ _ _ p hp hn x
    obtain ⟨T,_,_,q,z,rfl,hq,hz,hq',hz'⟩ := Etale.peel hp hn
    obtain ⟨y,rfl⟩ := ih z hz hz' x
    have hs (a b : R) (ha : q a = 0) (hb : q b = 0) : a*b = 0 := by
      have hu := Ideal.mul_mem_mul (show a ∈ RingHom.ker q from ha)
        (show b ∈ RingHom.ker q from hb)
      rwa [← sq,hq',Ideal.mem_bot] at hu
    obtain ⟨w,rfl⟩ := h q hq hs y
    exact ⟨w,rfl⟩

theorem square_lift {A : Type} [CommRing A] [Algebra K A] [IsNoetherianRing A]
    (p : A →ₐ[K] B) (hp : Function.Surjective p) : Nonempty (SquareLift p) := by
  let I := RingHom.ker p
  let J := squareIdeal I
  let q := Ideal.Quotient.mkₐ K J
  let f := Ideal.Quotient.liftₐ J p (squareIdeal_le I)
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨a,rfl⟩ := hp b
    exact ⟨q a,rfl⟩
  have hker : RingHom.ker f = I.map q := by
    ext z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K J z
    rw [Ideal.mem_map_iff_of_surjective q (Ideal.Quotient.mkₐ_surjective K J)]
    exact ⟨fun ha => ⟨a,ha,rfl⟩,fun ⟨b,hb,he⟩ => (congrArg f he.symm).trans hb⟩
  obtain ⟨n,hn⟩ := exists_pow_le_squareIdeal I
  have hk : (RingHom.ker f)^(n+1) = ⊥ := by
    rw [hker,← Ideal.map_pow]
    exact le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr fun _ ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hn (Ideal.pow_le_pow_right (Nat.le_succ _) ha)))
  obtain ⟨y,hy⟩ := thick_lift h n f hf hk (AlgHom.id K B)
  choose r hr using fun b => Ideal.Quotient.mk_surjective (y b)
  exact ⟨⟨y,r,hr,fun b => (congrArg f (hr b)).trans (DFunLike.congr_fun hy b)⟩⟩

theorem reduced [CharP K 2] [Algebra.FiniteType K B] : IsReduced B := by
  obtain ⟨n,p,hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K B)
  obtain ⟨f⟩ := square_lift h p hp
  exact (f.cartier ((Cartier.field K).polynomial _)).reduced

end PhaseTwo.UpperField
