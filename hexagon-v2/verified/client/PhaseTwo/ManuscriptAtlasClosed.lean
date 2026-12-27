import PhaseTwo.ManuscriptAtlasFamily

/-!
# Testing stability on closed points in a single affine chart
-/
namespace PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Bar.FiniteGroup
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {X : G.AlgebraAction R}
    {T L : Subalgebra K E} {Z P : Ideal T} {I : Ideal L}

/-- Vanishing of a regular germ at a point. -/
def Vanish (P : Ideal T) (x : E) : Prop :=
  ∃ b a : T, b ∉ P ∧ x * (b : E) = a ∧ a ∈ P

theorem vanish_iff (hs : Stalk P L I) {x : E} : Vanish P x ↔ x ∈ idealSet I := by
  constructor
  · rintro ⟨b,a,hb,he,ha⟩
    obtain ⟨hv,hv'⟩ := hs.satisfies (a := a) hb he
    exact ⟨hv,hv'.mpr ha⟩
  rintro ⟨hv,hv'⟩
  obtain ⟨b,a,hb,he⟩ := hs.present hv
  exact ⟨b,a,hb,he,(hs.satisfies hb he).choose_spec.mp hv'⟩

def Defined (σ : E →ₐ[K] E) (P : Ideal T) : Prop :=
  ∀ x : T, Germ P (σ x)

variable {σ : E →ₐ[K] E}

theorem Defined.generate {s : Finset T} (hg : Algebra.adjoin K (s : Set T) = ⊤)
    (hs : Stalk P L I) (h : ∀ t ∈ s, Germ P (σ t)) : Defined σ P := by
  have he : Algebra.adjoin K (s : Set T) ≤ L.comap (σ.comp T.val) := by
    apply Algebra.adjoin_le
    exact fun x hx => (germ_iff hs).mp (h x hx)
  rw [hg] at he
  exact fun x => (germ_iff hs).mpr (he (show x ∈ (⊤ : Subalgebra K T) from trivial))

theorem Defined.shrink [Algebra.FiniteType K T] [IsFractionRing T E]
    (h : Defined σ P) (hp : P.IsPrime) :
    ∃ b ∉ P, ∀ M : Ideal T, M.IsPrime → b ∉ M → Defined σ M := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := T)
  choose b a hb he using h
  refine ⟨∏ i ∈ s, b i,fun hm => ?_,fun M hM h' => ?_⟩
  · obtain ⟨i,_,hi⟩ := (hp.prod_mem_iff).mp hm
    exact hb i hi
  obtain ⟨L,I,hl⟩ := stalk_exists hM
  exact Defined.generate hs hl fun i hi =>
    ⟨_,_,fun h₀ => h' (hM.prod_mem_iff.mpr ⟨i,hi,h₀⟩),he i⟩

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {H : Subgroup (G.Point K)}

/-- The closed points of the closed subset map back to it whenever the
rational translation lands in this chart. No condition on derivatives. -/
def ClosedStable (X : G.AlgebraAction R) (H : Subgroup (G.Point K)) (Z : Ideal T) : Prop :=
  ∀ g ∈ H, ∀ M : Ideal T, M.IsMaximal → Z ≤ M → Defined (translate X E g) M →
    ∀ z ∈ Z, Vanish M (translate X E g z)

variable [Algebra.FiniteType K T] [IsFractionRing T E]

theorem ClosedStable.generic (h : ClosedStable X H Z) (g : G.Point K) (hg : g ∈ H)
    (hp : P.IsPrime) (hz : Z ≤ P) (hd : Defined (translate X E g) P) (x : T) (hx : x ∈ Z) :
    Vanish P (translate X E g x) := by
  let := isJacobsonRing_of_finiteType (A := K) (B := T)
  obtain ⟨s,hs,hs'⟩ := hd.shrink hp
  obtain ⟨b,a,hb,he⟩ := hd x
  refine ⟨b,a,hb,he,?_⟩
  have hh : a * (s*b) ∈ P.jacobson := by
    refine Ideal.mem_sInf.mpr fun M hM => ?_
    obtain ⟨hpm,hm⟩ := hM
    by_cases hk : s*b ∈ M
    · exact M.mul_mem_left _ hk
    have hs₀ : s ∉ M := fun h₀ => hk (M.mul_mem_right _ h₀)
    have hb₀ : b ∉ M := fun h₀ => hk (M.mul_mem_left _ h₀)
    obtain ⟨L,I,hl⟩ := stalk_exists hm.isPrime
    have hi := (vanish_iff hl).mp (h g hg M hm (hz.trans hpm) (hs' M hm.isPrime hs₀) x hx)
    exact M.mul_mem_right _ ((hl.satisfies (a := a) hb₀ he).choose_spec.mp hi.choose_spec)
  rw [←Ideal.radical_eq_jacobson,hp.radical] at hh
  exact (hp.mem_or_mem hh).resolve_right (hp.mul_notMem hs hb)

end
end PhaseTwo.ManuscriptEmbedding.Atlas
