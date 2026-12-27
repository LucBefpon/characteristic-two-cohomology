import PhaseTwo.ManuscriptChowTranslate

/-!
# Uniqueness of the homomorphism defined by general translates
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open AffineGroup Motion
variable {D : Type} [CommRing D] [Algebra F R] [Algebra F D]
    {G : AffineGroup F R} {S T : Paths F R} {m : Motion F R D}
    {φ ψ : CH3 F R →ₗ[ℤ] CH₀ F D}

theorem Motion.Pullback.unique [IsDomain R] (hφ : m.Pullback S φ) (hψ : m.Pullback S ψ) :
    φ = ψ := by
  let q := (relations F (codimThree F R)).mkQ
  have h : φ.comp q = ψ.comp q := by
    apply Finsupp.lhom_ext
    rintro ⟨I,h⟩ n
    obtain ⟨z,_,ha,hb⟩ := ((hφ I h).both (hψ I h)).get
    have he : φ (q (cycle _ I h)) = ψ (q (cycle _ I h)) := ha.equal hb rfl
    rw [show Finsupp.single (⟨I,h⟩ : {J // (codimThree F R).bound J}) n =
          n • cycle (codimThree F R) I h from by
        rw [cycle,Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul]
    exact congrArg (n • ·) he
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (relations F _).mkQ_surjective x
  exact LinearMap.congr_fun h a

theorem Motion.Pullback.restrict (h : m.Pullback T φ) (le : S.points ⊆ T.points) :
    m.Pullback S φ := by
  intro I hI
  obtain ⟨s,hs,hg⟩ := h I hI
  exact ⟨s,hs,fun z hz => hg z (le hz)⟩

theorem bridge (hs : G.ε ∈ S.points) (ht : G.ε ∈ T.points)
    (z : R →ₐ[F] F) (hz : z ∈ S.points) (w : R →ₐ[F] F) (hw : w ∈ T.points) :
    ∃ γ : R →ₐ[F] F[X], atPoint γ 0 = z ∧ atPoint γ 1 = w := by
  obtain ⟨x,hx,hx'⟩ := S.connect z hz _ hs
  obtain ⟨y,hy,hy'⟩ := T.connect _ ht w hw
  let u := (⟨x⟩ : G.Point F[X])
  let v := (⟨y⟩ : G.Point F[X])
  have he (s : F) : atPoint (u*v).eval s =
      ((⟨atPoint x s⟩ : G.Point F) * ⟨atPoint y s⟩).eval :=
    congrArg Point.eval (map_mul (Point.extend (Polynomial.aeval s)) u v)
  refine ⟨(u*v).eval,?_,?_⟩
  · rw [he,hx,hy]
    exact congrArg Point.eval (mul_one (⟨z⟩ : G.Point F))
  rw [he,hx',hy']
  exact congrArg Point.eval (one_mul (⟨w⟩ : G.Point F))

theorem Motion.Pullback.independent [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D]
    (hd : DimensionThree F D) (hs : G.ε ∈ S.points) (ht : G.ε ∈ T.points)
    (hφ : m.Pullback S φ) (hψ : m.Pullback T ψ) : φ = ψ := by
  let U : Paths F R :=
    { points := S.points ∪ T.points
      dense := fun s h => by
        obtain ⟨z,hz,he⟩ := S.dense s h
        exact ⟨z,Or.inl hz,he⟩
      connect := by
        rintro z (hz|hz) w (hw|hw)
        · exact S.connect z hz w hw
        · exact bridge hs ht z hz w hw
        · exact bridge ht hs z hz w hw
        exact T.connect z hz w hw }
  obtain ⟨χ,hχ⟩ := m.pullback U hd
  exact (hφ.unique (hχ.restrict (fun _ h => Or.inl h))).trans
    (hψ.unique (hχ.restrict (fun _ h => Or.inr h))).symm

end
end PhaseTwo.ManuscriptChow
