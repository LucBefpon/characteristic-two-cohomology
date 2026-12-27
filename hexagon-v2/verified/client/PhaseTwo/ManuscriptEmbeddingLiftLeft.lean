import PhaseTwo.ManuscriptEmbeddingLiftRows

/-!
# Covariance in the other variable
-/
namespace PhaseTwo.ManuscriptEmbedding.Lift
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular CharTwo.Symbol CharTwo.Highest
open _root_.PhaseTwo.ManuscriptProduct
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {q : d.SectionData} {ρ : F.P} {r s z x : A}


open CharTwo.Bar.FiniteGroup
variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {f : G.Point K → V}

variable {a : F.P} {Z : G.Point K → G.Point K → V}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem reverse_upper (w : d.Representative) {v : G.Point K} (hv : v ∈ F.Uminus) :
    w.n⁻¹*v*w.n ∈ F.U := by
  have he : w.n⁻¹ * (w.n⁻¹*v*w.n) * w.n = v := by
    rw [w.inv,←mul_assoc,←mul_assoc,show w.n*w.n = 1 from by simpa only [w.inv] using inv_mul_cancel w.n,
      one_mul,mul_assoc,show w.n*w.n = 1 from by simpa only [w.inv] using inv_mul_cancel w.n,mul_one]
  exact unipotents_conj hv ((w.opposite _).mpr (he.symm ▸ hv.1))

theorem Extension.lower (h : Extension q a (onCell q f) Z) (hp : q.parameters.RootSpaces)
    (g y v : G.Point K) (hv : v ∈ F.Uminus) : Z (g*v) y = Z g y := by
  refine (h.right (g*v)).compare q (h.right g) (g*q.representative.n) ?_ y
  intro u hu
  let n := q.representative.n
  let w := n⁻¹*v⁻¹*n*u
  have hw : w ∈ F.U := hp.upper_mul _ (reverse_upper q.representative (unipotents_inv hv)) _ hu
  have he : g*v*n*w = g*n*u := by unfold w; group
  have ht := h.value (g*v) w hw
  unfold onCell at ht
  rw [he] at ht
  exact ht.trans (h.value g u hu).symm

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Extension.torus (h : Extension q a (onCell q f) Z) (ha : -d.w₀ a = a)
    (hT : ∀ g t, f (g * F.T.τ t) = f g)
    (g y : G.Point K) (t : TorusPoints K F.rank) :
    Z (g * F.T.τ t) y = (character (-a) t : K) • Z g y := by
  let c := (character (-a) t : K)
  refine (h.right _).compare q ((h.right g).map (c • LinearMap.id)) (g*q.representative.n) ?_ y
  intro u hu
  let n := q.representative.n
  let k := F.T.τ t
  obtain ⟨t',he,hχ⟩ := q.representative.acts t
  change n⁻¹ * k * n = F.T.τ t' at he
  let z := F.T.τ t'
  have hz : n⁻¹*k*n = z := he
  let w := z⁻¹*u*z
  have hw : w ∈ F.U := F.normalize ⟨t',rfl⟩ hu
  have hw' : g*k*n*w*z⁻¹ = g*n*u := by
    unfold w
    rw [←hz]
    group
  have hw'' : g*k*n*w*n = g*n*u*n*k := by
    unfold w
    rw [←hz]
    have hn : n*n = 1 := by simpa only [show n⁻¹ = n from q.representative.inv] using inv_mul_cancel n
    calc
      _ = g*n*u*n⁻¹*k*(n*n) := by group
      _ = _ := by rw [hn,mul_one,show n⁻¹ = n from q.representative.inv]
  have ht := (h.right (g*k)).torus q.separates (g*k*n*w) t'⁻¹
  have hc : character (-a) t'⁻¹ = character (-a) t := by
    rw [character_inv,←hχ,map_neg,show d.w₀ a = -a from neg_eq_iff_eq_neg.mp ha,
      neg_neg,character_neg]
  rw [map_inv,hw',hc,h.value _ _ hw,onCell,hw'',hT] at ht
  rw [h.value g u hu]
  unfold onCell
  exact ht

end
end PhaseTwo.ManuscriptEmbedding.Lift
