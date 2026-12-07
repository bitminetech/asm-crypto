import Proofs.BlsPsi.RISCVReturn
import Proofs.BlsPsi.RISCVNormalizationReplay
import Proofs.BlsPsi2.RISCVSetup

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_keeps_register)
open Crypto.BlsPsi2.RISCV64 (loadImmediate immediate_effect)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)

def statusPacket := [loadImmediate 10 0#64]

theorem status_checked : checkFragment riscvInstructions 262 statusPacket = true := by decide +kernel

def withStatus (s : CPU) := runDecoded statusPacket s
def finishedCPU (s : CPU) := runDecoded epilogue (withStatus s)

theorem status_form (s : CPU) :
    withStatus s = (s.advance 2).put 10 0#64 := immediate_effect s 10 0#64

theorem status_replay {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+262#64) :
    Replay riscvInstructions base s (observations statusPacket s) (withStatus s) :=
  fragment_replay status_checked pc (ctx.mapped.loaded .wrapper) (ctx.mapped.grants .wrapper)
    (sized_phase_grants (⟨by simp,by simp⟩ : SizedWindows 400 [] [] s) (by decide +kernel))

theorem finish {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+262#64) (stack : s.reg 2 = c.cpu.reg 2-400#64)
    (words : StackWords c.cpu s) :
    Replay riscvInstructions base s (observations statusPacket s ++ observations epilogue (withStatus s))
      (finishedCPU s) ∧ Restored c.cpu (withStatus s) (finishedCPU s) ∧
      (finishedCPU s).reg 10 = 0#64 := by
  let mid := withStatus s
  have p0 := status_replay ctx pc
  have midPC : mid.pc = base+264#64 := by
    rw [show mid = _ from status_form s]
    change s.pc+2#64 = _
    rw [pc,BitVec.add_assoc]; rfl
  have midSP : mid.reg 2 = c.cpu.reg 2-400#64 := by
    have eq : mid.reg 2 = s.reg 2 := run_keeps_register statusPacket s 2 (by decide +kernel)
    exact eq.trans stack
  have status : mid.reg 10 = 0#64 := by
    rw [show mid = _ from status_form s]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put,if_neg,if_pos]
  have mem : mid.mem = s.mem := by rw [show mid = _ from status_form s]; rfl
  have saved : StackWords c.cpu mid := by
    refine ⟨?_,?_⟩
    · rw [mem]; exact words.link
    · intro i; rw [mem]; exact words.registers i
  have p1 := leave_replay (ctx.advance p0) midPC midSP
  have after := return_effect c.cpu mid midSP saved c.returnAligned
  have walk : Replay riscvInstructions base s (observations statusPacket s ++ observations epilogue mid)
      (finishedCPU s) := normalize_append p0 p1
  exact ⟨walk,after,after.status.trans status⟩

end Crypto.BlsPsi.RISCV64
