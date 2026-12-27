import PhaseTwo.RepLieParameter

/-!
# Sums of tangent directions realized by products of conjugations
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}

open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {y : G.lie} {hy : G.rsq y = 0}


def CanMove (y : G.lie) (L : U → G.lie) : Prop :=
  ∃ g : U → G.Point K, g 0 = 1 ∧
  ∀ {R ι : Type} [CommRing R] [Algebra K R] {x : R →ₐ[K] K}
      {v : ι → tangentSpace x} {z : (R →ₐ[K] K) → U} {dz : ι → U}
      {f : (R →ₐ[K] K) → G.lie} {df : ι → G.lie},
      DAt v z dz → DAt v f df → z x = 0 → f x = y →
      DAt v (fun t => localAd (g (z t)) (f t)) (fun i => L (dz i) + df i)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem CanMove.zero : CanMove y (fun _ : U => 0) := by
  refine ⟨fun _ => 1,rfl,?_⟩
  intro R ι _ _ x v z dz f df _ hf _ _
  simpa only [localAd_one,zero_add] using hf

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem CanMove.add {L N : U → G.lie} (h : CanMove y L) (k : CanMove y N) :
    CanMove y (fun u => L u + N u) := by
  obtain ⟨g,hg,hg'⟩ := h
  obtain ⟨r,hr,hr'⟩ := k
  refine ⟨fun u => g u * r u,by simp only [hg,hr,mul_one],?_⟩
  intro R ι _ _ x v z dz f df hz hf h₀ hy
  have hv := hr' hz hf h₀ hy
  have hu := hg' hz hv h₀ (by rw [h₀,hr,localAd_one,hy])
  simpa only [localAd_mul,add_assoc] using hu

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem CanMove.sum {J : Type} (s : Finset J) (p : J → U → G.lie)
    (h : ∀ j, CanMove y (p j)) : CanMove y (fun u => ∑ j ∈ s, p j u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (CanMove.zero (y := y) (U := U))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

open CharTwo.AffineGroup.Flag
theorem CanMove.parameter [Infinite K] {F : G.Flag} {a : F.P} (p : F.Parameter a)
    (l : U →ₗ[K] K) : CanMove y (fun u => l u • G.model.ad y p.vector) := by
  refine ⟨fun u => p.u (l u),by simp only [map_zero,p.zero],?_⟩
  intro R ι _ _ x v z dz f df hz hf h₀ hy
  rw [← hy]
  exact (hz.lin l).parameter p (by rw [h₀,map_zero]) hf

theorem motion_of_move {L : orbitImage y → G.lie} (h : CanMove y L)
    (c : orbitImage y →ₗ[K] K) (he : ∀ u : orbitImage y, u.val = c u • y + L u) :
    Nonempty (LieMotion y) := by
  obtain ⟨g,hg,hg'⟩ := h
  refine ⟨{
    move := fun u b => (1 + c u) • localAd (g u) b
    scale := fun u => 1 + c u
    init := fun a => by rw [hg,localAd_one,map_zero,add_zero,one_smul]
    scale_zero := by rw [map_zero,add_zero]
    orbit := fun u => ⟨g u,fun _ => rfl⟩
    deriv := ?_
    reg := fun hz => (Reg.const (1 : K)).add (hz.lin c)
  }⟩
  intro R ι _ _ x v z dz f df hz hf h₀ hy
  have hc := (DAt.const v (1 : K)).add (hz.lin c)
  refine (hc.smul (hg' hz hf h₀ hy)).congr (fun _ => rfl) (fun i => ?_)
  rw [h₀,map_zero,hg,localAd_one,hy,add_zero,one_smul,zero_add,he]
  abel


end PhaseTwo.Rep
