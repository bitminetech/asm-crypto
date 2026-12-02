import Proofs.AES128CTR.X86MixColumnLoop
import Proofs.AES128CTR.X86MixRowReplay
import Proofs.AES128CTR.X86MixFrame
import Proofs.AES128CTR.X86SboxMultiplyReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted)

def columnCode : List Instr := mixTopLoad :: (List.finRange 8).flatMap xtimeLaneCode

set_option maxRecDepth 8192 in
theorem mix_column_fragments_checked :
    checkFragment .mix 0xd5 (mixColumnGate 0x66#64) = true ∧
      checkFragment .mix 0xda columnCode = true ∧
      checkFragment .mix 0x12f [mixResetIndex] = true ∧
      checkFragment .mix 0x140 [mixResetIndex] = true := by
  decide +kernel

theorem column_execution (s : Cpu) : execute columnCode s = finishMixColumns s := by
  have sequence (t : Cpu) (lanes : List (Fin 8)) :
      execute (lanes.flatMap xtimeLaneCode) t = lanes.foldl runXtimeLane t := by
    induction lanes generalizing t with
    | nil => rfl
    | cons i tail ih =>
      rw [List.flatMap_cons]
      simp only [execute, List.foldl_append, List.foldl_cons, runXtimeLane] at ih ⊢
      exact ih _
  exact sequence _ _

structure MixColumnPermissions (a : Authority) (s : Cpu) : Prop where
  input : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩
  scratchRead : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩
  scratchWrite : ∀ off, off + 8 ≤ 64 → DataPermitted a ⟨true, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩

private theorem column_data (a : Authority) (s : Cpu) (perms : MixColumnPermissions a s) : DataGrants a columnCode s := by
  apply DataGrants.of_fixed _ _ [.rdi, .rsp] (by decide +kernel)
  intro op hit f present
  have bounded : columnCode.all (fun op => ((ctrAccessForms op).getD []).all
      (fun f => wordWindow .rdi 64 false f || (wordWindow .rsp 64 false f || wordWindow .rsp 64 true f))) = true := by decide +kernel
  have found := List.all_eq_true.mp (List.all_eq_true.mp bounded op hit) f present
  simp only [Bool.or_eq_true] at found
  rcases found with input | read | write
  · exact word_window_grant a s .rdi 64 false f input perms.input
  · exact word_window_grant a s .rsp 64 false f read perms.scratchRead
  · exact word_window_grant a s .rsp 64 true f write perms.scratchWrite

set_option maxRecDepth 8192 in
theorem finish_columns_observed (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none) (pc : s.rip = mixPC base 0xda)
    (apart : MixPlaneSeparation (s.regs.get .rdi) (s.regs.get .rsp))
    (perms : MixColumnPermissions a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (observations columnCode s) (finishMixColumns s) := by
  have result := finish_mix_columns_effect s live apart
  have status : (execute columnCode s).ms = none := by rw [column_execution]; exact result.2.2.2.1
  have run := fragment_observed mix_column_fragments_checked.2.1 (pc.trans (mix_at base _))
    code entry (column_data a s perms) status
  rw [column_execution] at run
  exact run

theorem finish_columns_public {s t : Cpu} (same : PublicRegisters [.rdi, .rsp] s t)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (apartS : MixPlaneSeparation (s.regs.get .rdi) (s.regs.get .rsp))
    (apartT : MixPlaneSeparation (t.regs.get .rdi) (t.regs.get .rsp)) :
    observations columnCode s = observations columnCode t := by
  apply (public_fragment same (by decide +kernel) ?_ ?_).1
  · rw [column_execution]; exact (finish_mix_columns_effect s liveS apartS).2.2.2.1
  · rw [column_execution]; exact (finish_mix_columns_effect t liveT apartT).2.2.2.1

end Crypto.AES128CTR.X86_64
