import Target
import HalfWitness

open Matrix Filter
open scoped BigOperators MatrixOrder ComplexOrder Topology

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hInv := TwoBE3.invariant_of_conjugate Overlap.Z Overlap.P Overlap.Z_hermitian Overlap.Z_sq
    (by simpa only [Overlap.Z_hermitian] using Overlap.Z_conjP)
  have h' := h 2 TwoBE3.G2 Overlap.reprZ Overlap.A Overlap.P
    Overlap.A_psd Overlap.A_trace Overlap.P_psd Overlap.P_trace hInv (1/2)
  have hlim := h' (Or.inl (by constructor <;> norm_num))
  change Tendsto (fun n : ℕ => Overlap.normalized (n+1)
    (Overlap.traceOverlap (TwoBE3.twirl Overlap.reprZ Overlap.A (n+1))
      (TwoBE3.twirl Overlap.reprZ Overlap.P (n+1)) (1/2))) atTop
    (𝓝 (Overlap.normalized 1 (Overlap.traceOverlap Overlap.A Overlap.P (1/2)))) at hlim
  rw [Overlap.unrestricted_eq] at hlim
  have hle : (Real.log (Real.sqrt (3/130)):EReal) ≤
      (Real.log (Real.sqrt (1/52)):EReal) :=
    ge_of_tendsto' hlim (fun n => Overlap.normalized_ge (n+1) (by omega))
  have hlt : Real.log (Real.sqrt (1/52)) < Real.log (Real.sqrt (3/130)) :=
    Real.log_lt_log (by positivity) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  exact (not_le_of_gt hlt) (EReal.coe_le_coe_iff.mp hle)
