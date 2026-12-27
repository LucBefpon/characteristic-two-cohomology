import QuotAtlasFibre
import CharTwo.VertexOrbitOpenProduct

/-! Pullback of the finite comparison to G, with both the homogeneous
quotient C_y/J_y and its explicit pointed affine presentation. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y z : B →ₐ[K] K}
    {u : G.Point K} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D n : ℕ}

def FibreConclusion (Y : G.AlgebraAction B) (y : B →ₐ[K] K) (j : R →ₐ[K] A) (n : ℕ) : Prop :=
  let J := reduced Y y
  let C := Y.schemeStabilizer y
  ∃ (hc : Covers j (charts j)) (hd : Covers (Y.orbitAt y) (charts (Y.orbitAt y)))
    (σ : B →ₐ[K] R) (q : Morphism (represented K (charts j)) (orbit Y y))
    (hj : j.comp σ = Y.orbitAt y) (h : FiniteCover q σ (2^n))
    (e : q.comp (parameter G hc) = projection Y y hd)
    (hm : Homogeneous C (projection Y y hd)) (ht : Homogeneous J (parameter G hc)),
    let down := projection Y y hd
    let up := parameter G hc
    let D := fiber q down
    let H := fiberRing σ y
    let ε := augmentation hj
    (∀ {S : Type} [CommRing S] [Algebra K S], J.points S ≤ C.points S) ∧
    Homogeneous (inside C J) (toFiber hm e) ∧
    (∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K (charts j) S) (g : G.Point S),
      q.app (ht.act g p) = hm.act g (q.app p)) ∧
    Module.Finite K H ∧ Module.finrank K H = 2^n ∧
    (∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
       (p : H →ₐ[K] S) (l : S →ₐ[K] T),
       fibreSpec hd h T (l.comp p) = D.map l (fibreSpec hd h S p)) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S],
       fibreSpec hd h S ((Algebra.ofId K S).comp ε) = fiberPoint e S) ∧
    (∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
       (l : S →ₐ[K] T) (p : G.Point S × D.obj S),
       changeMap l (trivialization hm ht e S p) =
         trivialization hm ht e T (Point.extend l p.1,D.map l p.2)) ∧
    (∀ {S : Type} [CommRing S] [Algebra K S] (p : G.Point S × D.obj S),
       (trivialization hm ht e S p).val.1 = p.1) ∧
    (∀ {S : Type} [CommRing S] [Algebra K S] (g : G.Point S) (c : C.scheme.Point S),
       (trivialization hm ht e S (g,(toFiber hm e).app c)).val = (g,up.app (g * C.incl.point c))) ∧
    ∃ v : Truncated.Model K n ≃ₐ[K] H,
      ε.comp v.toAlgHom = Truncated.origin K n ∧
      (∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
        (l : S →ₐ[K] T) (p : D.obj S), fibresAsTuples hd h v T (D.map l p) =
          Truncated.mapTuple l (fibresAsTuples hd h v S p)) ∧
      (∀ (S : Type) [CommRing S] [Algebra K S],
        fibresAsTuples hd h v S (fiberPoint e S) = Truncated.zeroTuple S n) ∧
      ∀ {S : Type} [CommRing S] [Algebra K S] [IsReduced S] (p : D.obj S),
        p = fiberPoint e S

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem root_fibre (red : G.Reductive) (e : z = y.comp (Y.act u⁻¹))
    (row : Y.OrbitRow z f F D) (Z : G.AlgebraAction C)
    (hf : Representation.FactorsFrobenius Z.rep)
    (he : Z.Equivariant Y (Y.firstInvariants.val.comp f))
    (hr : Module.finrank K (Y.orbitDifferential z).range + n = D) :
    FibreConclusion Y y (Y.orbitRoot y f red.smooth) n := by
  let hd := orbit_cover Y y red (original_injective row red.smooth e)
  let hc := root_charts red e row Z hf he
  obtain ⟨hj,_,_,_,_,hm,_,_,q,eq,h⟩ := root_finite red e row Z hf he hr
  have ht := root_quotient red e row Z hf he
  obtain ⟨fin,rank,v,hv⟩ := fibre_model red e row Z hf he hr
  refine ⟨hc,hd,ordinary row red.smooth,q,hj,h,eq,hm,ht,fun hx => hm.subgroup ht eq hx,
    fiber_quotient hm ht eq,fun p g => hm.act_compared ht eq g p,fin,rank,
    fun p l => fibreSpec_natural hd h p l,fun S _ _ => fibreSpec_origin eq hj h,
    fun l p => trivialization_natural hm ht eq l p,fun p => trivialization_over hm ht eq p,
    fun g c => trivialization_coset hm ht eq g c,v,hv,fun l p => fibreTuple_natural hd h v l p,
    fun S _ _ => fibreTuple_origin eq hj h hv,?_⟩
  intro S _ _ _ p
  obtain ⟨b,rfl⟩ := (fibreSpec hd h S).surjective p
  rw [Truncated.unique_on_reduced hv b,fibreSpec_origin eq hj h]

#print axioms root_fibre

end
end QuotAtlas
