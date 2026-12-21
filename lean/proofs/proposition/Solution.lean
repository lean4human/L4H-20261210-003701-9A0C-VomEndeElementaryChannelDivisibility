-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Quantum.QuantumChannels.ElementaryChannelDivisibility

open Matrix
open scoped BigOperators ComplexOrder
open D5.S3.Quantum.Foundation.FiniteKrausChannel PhyslibLeaf
open D5.S3.Quantum.QuantumChannels.ElementaryChannelDivisibility

private theorem vomEnde_cp_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : MatrixMap n n ℂ) : vomEndeCP Φ ↔ MatrixMap.IsCompletelyPositive Φ := by
  change (Original8340Global.inputChoi Φ).PosSemidef ↔ MatrixMap.IsCompletelyPositive Φ
  constructor
  · intro h
    apply (MatrixMap.choi_PSD_iff_CP_map Φ).mpr
    convert h.submatrix Prod.swap using 1
    ext p q
    rfl
  · exact Original8340Global.inputChoi_posSemidef Φ

private theorem vomEnde_cptp_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : vomEndeMatrixMap n) : vomEndeCPTP Φ ↔ CPTP Φ :=
  and_congr (vomEnde_cp_iff Φ) Iff.rfl

private theorem vomEnde_kraus_iff {n : Type*} {ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (K : ι → Matrix n n ℂ) (Φ : vomEndeMatrixMap n) :
    vomEndeKrausRepresentation K Φ ↔ MatrixMap.of_kraus K K = Φ := by
  constructor
  · intro h
    apply LinearMap.ext
    intro X
    simpa only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk] using h X
  · intro h X
    simpa only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk] using
      congrArg (fun f : vomEndeMatrixMap n => f X) h

private theorem vomEnde_divides_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : vomEndeMatrixMap n) (x y : n → ℂ) :
    vomEndeDivides Φ x y ↔ Divides Φ x y := by
  change (∃ t : ℝ, 0 < t ∧ t < 1 ∧ vomEndeCP (Φ.comp (elementaryInverse t x y))) ↔ _
  simp only [Divides, vomEnde_cp_iff]

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ _ hcard
  have classification := result (n := n) hcard
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ K Φ hΦ hK x y hxy
    have h := classification.2.1 ι K Φ
      ((vomEnde_cptp_iff Φ).mp hΦ) ((vomEnde_kraus_iff K Φ).mp hK) x y hxy
    exact h.trans (vomEnde_divides_iff Φ x y).symm
  · intro ι _ K Φ hΦ hK
    have h := classification.2.2.1 ι K Φ
      ((vomEnde_cptp_iff Φ).mp hΦ) ((vomEnde_kraus_iff K Φ).mp hK)
    exact h.trans (exists_congr fun x => exists_congr fun y =>
      and_congr Iff.rfl (vomEnde_divides_iff Φ x y).symm)
  · obtain ⟨Φ, hΦ, hE, hNoS⟩ := classification.2.2.2.2
    refine ⟨Φ, (vomEnde_cptp_iff Φ).mpr hΦ, ?_, ?_⟩
    · obtain ⟨x, y, hxy, hD⟩ := hE
      exact ⟨x, y, hxy, (vomEnde_divides_iff Φ x y).mpr hD⟩
    · intro ι _ K hK x y hxy
      exact hNoS ι K ((vomEnde_kraus_iff K Φ).mp hK) x y hxy
