import PhaseTwo.NormalizeLift
import PhaseTwo.RepCommon

/-!
# Normal test rings meeting an orbit

A map whose translates jointly separate the coordinates meets the
regularity locus of a finite equivariant birational model. This suffices
to lift it, although its image need not be dense by itself.
-/
namespace PhaseTwo.Normalize
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.TangentAndRees
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K B S R : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R] {i : B →ₐ[K] S}

open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.Orbit

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction S}

omit [CharP K 2] in
theorem trans_fraction [Algebra.FiniteType K B] [IsDomain R]
    (hn : Normalizes X Y i) (p : B →ₐ[K] R)
    (hp : ∀ b, b ≠ 0 → ∃ g, p (X.act g b) ≠ 0) (s : S) :
    ∃ a b, p b ≠ 0 ∧ s * i b = i a := by
  let := hn.domain
  let : Algebra.FiniteType K S := by
    rw [← RingHom.finiteType_algebraMap,← i.comp_algebraMap]
    exact hn.finite.finiteType.comp (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨U,hU⟩ := Algebra.FiniteType.out (R := K) (A := S)
  choose a b hb he using hn.birational
  obtain ⟨g,hg⟩ := hp (∏ t ∈ U, b t) (Finset.prod_ne_zero_iff.mpr fun t _ => hb t)
  rw [map_prod,map_prod,Finset.prod_ne_zero_iff] at hg
  let Q : Subalgebra K S :=
    { carrier := {t | ∃ x y : B, p y ≠ 0 ∧ t * i y = i x}
      one_mem' := ⟨1,1,by simp,by simp⟩
      zero_mem' := ⟨0,1,by simp,by simp⟩
      algebraMap_mem' c := ⟨algebraMap K B c,1,by simp,by simp⟩
      add_mem' := by
        rintro c e ⟨u,v,hv,hc⟩ ⟨w,z,hz,he'⟩
        refine ⟨u*z+w*v,v*z,by rw [map_mul]; exact mul_ne_zero hv hz,?_⟩
        rw [map_mul,map_add,map_mul,map_mul,← hc,← he']
        ring
      mul_mem' := by
        rintro c e ⟨u,v,hv,hc⟩ ⟨w,z,hz,he'⟩
        refine ⟨u*w,v*z,by rw [map_mul]; exact mul_ne_zero hv hz,?_⟩
        rw [map_mul,map_mul,← hc,← he',mul_mul_mul_comm] }
  have hle : Algebra.adjoin K (U : Set S) ≤ Q.comap (Y.act g) := by
    apply Algebra.adjoin_le
    intro t ht
    refine ⟨X.act g (a t),X.act g (b t),hg t ht,?_⟩
    change Y.act g t * i _ = _
    rw [← Equivariant.on_act hn.equivariant,← Equivariant.on_act hn.equivariant,← map_mul,he]
  rw [hU] at hle
  have hs : Y.act g (Y.act g⁻¹ s) ∈ Q := hle (show Y.act g⁻¹ s ∈ (⊤ : Subalgebra K S) from trivial)
  rw [← AlgHom.comp_apply,← act_mul,mul_inv_cancel,act_one,AlgHom.id_apply] at hs
  exact hs

theorem trans_lift [Algebra.FiniteType K B] [IsDomain R] [IsIntegrallyClosed R]
    (hn : Normalizes X Y i) (p : B →ₐ[K] R)
    (hp : ∀ b, b ≠ 0 → ∃ g, p (X.act g b) ≠ 0) :
    ∃ f : S →ₐ[K] R, f.comp i = p := by
  let := hn.target
  exact lift_fraction hn.injective hn.squares p (trans_fraction hn p hp)

def orbitKernel (X : G.AlgebraAction B) (p : B →ₐ[K] R) : Ideal B :=
  ⨅ g : G.Point K, RingHom.ker ((p.comp (X.act g)).toRingHom)

omit [CharP K 2] in
theorem orbitKernel_mem (X : G.AlgebraAction B) (p : B →ₐ[K] R) (b : B) :
    b ∈ orbitKernel X p ↔ ∀ g : G.Point K, p (X.act g b) = 0 := by
  rw [orbitKernel,Submodule.mem_iInf]
  rfl

omit [CharP K 2] in
theorem orbitKernel_le (X : G.AlgebraAction B) (p : B →ₐ[K] R) :
    orbitKernel X p ≤ RingHom.ker p := by
  intro b hb
  have h := (orbitKernel_mem X p b).mp hb 1
  rw [act_one] at h
  exact h

omit [CharP K 2] in
theorem orbitKernel_stable (X : G.AlgebraAction B) (p : B →ₐ[K] R)
    (g : G.Point K) {b : B} (h : b ∈ orbitKernel X p) :
    X.act g b ∈ orbitKernel X p := by
  apply (orbitKernel_mem X p _).mpr
  intro t
  rw [← AlgHom.comp_apply (X.act t),← act_mul]
  exact (orbitKernel_mem X p b).mp h _

omit [CharP K 2] in
theorem generic_point [IsAlgClosed K] [Algebra.FiniteType K B] [IsDomain R]
    (X : G.AlgebraAction B) (p : B →ₐ[K] R)
    (hf : (Set.range (fun y : B →ₐ[K] K => orbitKernel X y)).Finite) :
    ∃ y : B →ₐ[K] K, orbitKernel X y = orbitKernel X p := by
  classical
  let J := orbitKernel X p
  let P := RingHom.ker p
  let U := {I ∈ Set.range (fun y : B →ₐ[K] K => orbitKernel X y) | ¬ I ≤ P}
  let := (hf.subset (show U ⊆ _ from fun _ h => h.1)).fintype
  have hh (I : U) : ∃ a : B, a ∈ I.val ∧ p a ≠ 0 := by
    by_contra! h
    exact I.property.2 (fun b hb => h b hb)
  choose b hb hn using hh
  let z := ∏ I : U, b I
  have hz : p z ≠ 0 := by
    rw [show z = _ from rfl,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hn a
  obtain ⟨y,hy,he⟩ : ∃ y : B →ₐ[K] K, J ≤ RingHom.ker y ∧ y z ≠ 0 := by
    by_contra! h
    have hm := (Vertex.vanishes_iff_radical K J z).mp h
    have hp : z ∈ P := (RingHom.ker_isPrime p).isRadical (Ideal.radical_mono (orbitKernel_le X p) hm)
    exact hz hp
  have hle : orbitKernel X y ≤ P := by
    by_contra h
    let I : U := ⟨orbitKernel X y,⟨y,rfl⟩,h⟩
    have h0 : y (b I) = 0 := orbitKernel_le X y (hb I)
    apply he
    rw [show z = _ from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ I) h0
  exact ⟨y,le_antisymm
    (fun a ha => (orbitKernel_mem X p a).mpr fun g => hle (orbitKernel_stable X y g ha))
    (fun a ha => (orbitKernel_mem X y a).mpr fun g => hy (orbitKernel_stable X p g ha))⟩

end
end PhaseTwo.Normalize
