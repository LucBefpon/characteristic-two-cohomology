import PhaseTwo.TraceCancellation
import PhaseTwo.TraceOrbit

/-!
# Compatibility with all stable radical ideals

Track the square of every translate of the input. Membership in a fixed
ideal for all of these squares is a linear condition stable under the
group action. This allows us to apply the top product and its conjugates
before invoking cancellation of the orbit ideal.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.Vertex.FRegular CharTwo.Canonical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {C : R →+ R}

/-- Every stable radical ideal, including every restriction ideal. -/
structure Common (X : G.AlgebraAction R) (S : R →+ R) : Prop where
  linear : FLinear 1 S
  one : S 1 = 1
  stable : ∀ I : Ideal R, I.IsRadical → (∀ g, ∀ x ∈ I, X.act g x ∈ I) →
    ∀ x ∈ I, S x ∈ I

variable [CharP K 2]

def squareSpace (X : G.AlgebraAction R) (I : Ideal R) : Submodule K R where
  carrier := {x | ∀ g, (X.act g x)^2 ∈ I}
  zero_mem' g := by rw [map_zero,zero_pow (by decide : 2 ≠ 0)]; exact I.zero_mem
  add_mem' {x y} hx hy g := by
    rw [map_add,AffineGroup.add_sq K]
    exact I.add_mem (hx g) (hy g)
  smul_mem' c x hx g := by
    rw [map_smul,smul_pow,Algebra.smul_def]
    exact I.mul_mem_left _ (hx g)

theorem squareSpace_stable (I : Ideal R) (g : G.Point K) {x : R} (hx : x ∈ squareSpace X I) :
    X.act g x ∈ squareSpace X I := by
  intro t
  rw [← AlgHom.comp_apply,← X.act_mul]
  exact hx _

variable [IsAlgClosed K] [Algebra.FiniteType K R] [IsDomain R]

theorem compatible (h : Generator C)
    (hc : ∀ (g : G.Point K) x, X.act g (C x) = C (X.act g x))
    {z v : R} (hv : v ≠ 0) (hz : C z = 1)
    (hpair : ∃ (n : G.Point K) (c : R), z^2 = c * (v * X.act n v))
    (hp : ∀ (S : Submodule K R), (∀ g, ∀ x ∈ S, X.act g x ∈ S) →
      ∀ y ∈ S, v * C y ^ 2 ∈ S) :
    Common X (C.comp (AddMonoidHom.mulLeft z)) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    change C (z*(x^2*y)) = x*C (z*y)
    rw [mul_left_comm,h.linear.square]
  · change C (z*1) = 1
    rw [mul_one,hz]
  intro I hI hi x hx
  change C (z*x) ∈ I
  let T := Set.range (fun g => X.act g v)
  let J := Ideal.span T
  have hmem (g : G.Point K) : X.act g v ∈ J := Ideal.subset_span ⟨g,rfl⟩
  have hvT : v ∈ T := ⟨1,by simp only [X.act_one,AlgHom.id_apply]⟩
  let S := squareSpace X (I*J^2)
  have hs (g : G.Point K) : ∀ y ∈ S, X.act g y ∈ S := fun _ hy => squareSpace_stable _ g hy
  have hzx : z*x ∈ S := by
    obtain ⟨n,c,he⟩ := hpair
    intro g
    have hzg : (X.act g z)^2 ∈ J^2 := by
      rw [← map_pow,he,map_mul,map_mul,← AlgHom.comp_apply,← X.act_mul,pow_two]
      exact (J*J).mul_mem_left _ (Ideal.mul_mem_mul (hmem _) (hmem _))
    rw [map_mul,mul_pow,mul_comm ((X.act g z)^2)]
    exact Ideal.mul_mem_mul (by rw [pow_two]; exact I.mul_mem_left _ (hi g x hx)) hzg
  have he : C (z*x)^4 ∈ I.radical := by
    apply cancel_ideal K T hvT hv
    rintro _ ⟨g,rfl⟩
    have ht := hp S hs _ (hs g⁻¹ _ hzx)
    have ht' : (X.act g (v * C (X.act g⁻¹ (z*x))^2))^2 ∈ I*J^2 := ht g
    rw [map_mul,map_pow,hc,act_inv_apply,mul_pow,← pow_mul,mul_comm ((X.act g v)^2)] at ht'
    exact ht'
  rw [hI.radical] at he
  exact hI ⟨4,he⟩

variable [Algebra.FiniteType K A] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {j : R →ₐ[K] A}

theorem Chart.common (e : Chart p X j) (red : G.Reductive) (hs : p.RootSpaces)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (h : Generator C) (hc : ∀ (g : G.Point K) x, X.act g (C x) = C (X.act g x))
    {z v : R} (hv : v ≠ 0) (hz : C z = 1) (hd : borel p (j z) = j v)
    (hpair : ∃ (n : G.Point K) (c : R), z^2 = c * (v * X.act n v)) :
    Common X (C.comp (AddMonoidHom.mulLeft z)) := by
  apply compatible h hc hv hz hpair
  intro S hS y hy
  obtain ⟨a,ha,he⟩ := e.preserve (G.separating_of_smooth red.smooth) S hS hy
  have hh : a = v*C y^2 := e.inj (by
    rw [he,e.decompose red hs hnod hrank hex hw himp h hc hz,hd,map_mul j,map_pow j])
  exact hh ▸ ha

end
end PhaseTwo.Trace
