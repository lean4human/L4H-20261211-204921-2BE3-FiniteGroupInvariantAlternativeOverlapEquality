import OverlapHalf
import Z2Twirl

open Matrix Filter
open scoped BigOperators MatrixOrder ComplexOrder Topology

namespace Overlap

theorem Z_hermitian : Zᴴ=Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Z,Matrix.conjTranspose_apply]

theorem Z_sq : Z*Z=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Z,Matrix.mul_apply,Fin.sum_univ_two]

noncomputable def reprZ : TwoBE3.G2 →* unitary (M 2) :=
  TwoBE3.representation Z Z_hermitian Z_sq

theorem twirl_A (n : ℕ) : TwoBE3.twirl reprZ A n=symMean n := by
  rw [reprZ,TwoBE3.twirl_representation]
  have h : Z*A*Z=B := by simpa only [Z_hermitian] using Z_conjA
  rw [h]
  rfl

theorem twirl_P (n : ℕ) : TwoBE3.twirl reprZ P n=tensor P n := by
  rw [reprZ,TwoBE3.twirl_representation]
  have h : Z*P*Z=P := by simpa only [Z_hermitian] using Z_conjP
  rw [h,← two_smul ℂ,smul_smul]
  norm_num
  rfl

noncomputable def spec {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ) (s : ℝ) := cfc (fun t : ℝ => if t=0 then 0 else t^s) T

noncomputable def traceOverlap {I : Type*} [Fintype I] [DecidableEq I]
    (T V : Matrix I I ℂ) (s:ℝ) : ℝ :=
  (trace (spec T s * spec V (1-s))).re

theorem half_traceOverlap {I : Type*} [Fintype I] [DecidableEq I]
    (T V : Matrix I I ℂ) (hT:T.PosSemidef) (hV:V.PosSemidef) :
    traceOverlap T V (1/2) = halfOverlap T V := by
  rw [traceOverlap,spec,spec,show (1:ℝ)-1/2=1/2 by norm_num,
    spectral_half _ hT,spectral_half _ hV,halfOverlap]

noncomputable def normalized (n : ℕ) (t : ℝ) : EReal :=
  if t=0 then ⊥ else ((Real.log t/(n:ℝ):ℝ):EReal)

theorem normalized_ge (n : ℕ) (hn:0<n) :
    (Real.log (Real.sqrt (3/130)) : EReal) ≤
      normalized n (traceOverlap (TwoBE3.twirl reprZ A n) (TwoBE3.twirl reprZ P n) (1/2)) := by
  rw [twirl_A,twirl_P,half_traceOverlap _ _ (symMean_psd n) (tensor_psd P P_psd n)]
  have h := halfOverlap_bound n
  have hp : 0 < Real.sqrt (3/130) := by positivity
  have hpos : 0 < halfOverlap (symMean n) (tensor P n) := (pow_pos hp n).trans_le h
  rw [normalized,ite_eq_right hpos.ne',EReal.coe_le_coe_iff]
  apply (le_div_iff₀ (by exact_mod_cast hn)).2
  have hl := Real.log_le_log (pow_pos hp n) h
  rw [Real.log_pow] at hl
  simpa [mul_comm] using hl

theorem unrestricted_eq :
    normalized 1 (traceOverlap A P (1/2)) = (Real.log (Real.sqrt (1/52)):EReal) := by
  rw [half_traceOverlap _ _ A_psd P_psd,half_unrestricted,normalized,
    ite_eq_right (by positivity),Nat.cast_one,div_one]

end Overlap
