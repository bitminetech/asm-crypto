import Proofs.BlsFp2Sqrt.RISCVReference
import Proofs.BlsFp2Sqrt.RISCVRootMany

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access reg_zero reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length runDecoded run_keeps_register)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.BlsFp2Sqrt (mask)

def releaseGuard : Op := .core (scalar (.branch .eq 19 0 40#64) 4)
def outputArgs : List Op := [addImmediate 11 2 96#64 2, move 12 9, addImmediate 13 0 6#64 2]

theorem guard_code : checkFragment riscvInstructions 288 [releaseGuard] = true := by decide +kernel
theorem output_args_code : checkFragment riscvInstructions 292 outputArgs = true := by decide +kernel

private theorem guard_effect (s : CPU) :
    releaseGuard.step s = if s.reg 19 = 0#64 then {s with pc := s.pc+40#64} else s.advance 4 := by
  change (if s.reg 19 == s.reg 0 then {s with pc := s.pc+40#64} else s.advance 4) = _
  rw [reg_zero]
  by_cases hit : s.reg 19 = 0#64 <;> simp [hit]

structure Guarded {base : Addr} (c : Invocation base) (s t : CPU) : Prop where
  pc : t.pc = if accepted c.cpu then base+292#64 else base+328#64
  ctx : Context c t
  memory : t.mem = s.mem
  registers : ∀ r, t.reg r = s.reg r

private theorem guard_state {base : Addr} {c : Invocation base} {s : CPU} (x : RootComputed c s) :
    Guarded c s (releaseGuard.step s) := by
  have run : Replay riscvInstructions base s (observations [releaseGuard] s) (releaseGuard.step s) :=
    fragment_replay guard_code x.pc (x.context.mapped.encoded .wrapper) (x.context.mapped.grants c .wrapper)
      ⟨rfl,trivial⟩
  have watch := x.context.advance run
  have br := guard_effect s
  rcases norm_tag_binary c.cpu with positive | negative
  · have keep : s.reg 19 = 1#64 := x.tag.trans positive
    have yes : accepted c.cpu = true := by rw [accepted_tag,positive]; rfl
    rw [if_neg (by rw [keep]; decide : s.reg 19 ≠ 0#64)] at br
    refine ⟨?_,watch,?_,?_⟩
    · rw [br,pc_advance,x.pc,yes]
      simp [BitVec.add_assoc]
    · rw [br,memory_advance]
    · intro r; rw [br,reg_advance]
  · have keep : s.reg 19 = 0#64 := x.tag.trans negative
    have no : accepted c.cpu = false := by rw [accepted_tag,negative]; decide
    rw [if_pos keep] at br
    refine ⟨?_,watch,?_,?_⟩
    · rw [br,x.pc,no]
      simp [BitVec.add_assoc]
    · rw [br]
    · intro r; rw [br]; rfl

theorem guard_pair {base : Addr} {c d : Invocation base} {s t : CPU}
    (a : RootComputed c s) (b : RootComputed d t) :
    ∃ trace, trace.length = 1 ∧ Native c s trace (releaseGuard.step s) ∧ Native d t trace (releaseGuard.step t) ∧
      Guarded c s (releaseGuard.step s) ∧ Guarded d t (releaseGuard.step t) := by
  have runS : Replay riscvInstructions base s (observations [releaseGuard] s) (releaseGuard.step s) :=
    fragment_replay guard_code a.pc (a.context.mapped.encoded .wrapper) (a.context.mapped.grants c .wrapper)
      ⟨rfl,trivial⟩
  have runT : Replay riscvInstructions base t (observations [releaseGuard] t) (releaseGuard.step t) :=
    fragment_replay guard_code b.pc (b.context.mapped.encoded .wrapper) (b.context.mapped.grants d .wrapper)
      ⟨rfl,trivial⟩
  have common : observations [releaseGuard] s = observations [releaseGuard] t := by
    change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
    rw [a.pc,b.pc]
  rw [← common] at runT
  exact ⟨_,observations_length _ _,.segment (i := .wrapper) a.context.mapped a.context.scopePermissions wrapper_sail runS,
    .segment (i := .wrapper) b.context.mapped b.context.scopePermissions wrapper_sail runT, guard_state a, guard_state b⟩

structure OutputPrepared (s out : CPU) : Prop where
  source : out.reg 11 = s.reg 2#5+96#64
  target : out.reg 12 = s.reg 9#5
  count : out.reg 13 = 6#64
  pc : out.pc = s.pc+6#64
  mem : out.mem = s.mem

theorem output_args_state (s : CPU) : OutputPrepared s (runDecoded outputArgs s) := by
  constructor <;>
    simp (config := {decide := true}) only [outputArgs, runDecoded, List.foldl_cons, List.foldl_nil,
      step_addi, select_move_step, reg_put, reg_advance, reg_zero, pc_put, pc_advance, memory_put,
      memory_advance, if_neg, if_pos, BitVec.zero_add, BitVec.add_assoc]
  all_goals rfl

theorem output_args_run {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (pc : s.pc = base+292#64) :
    Replay riscvInstructions base s (observations outputArgs s) (runDecoded outputArgs s) :=
  fragment_replay output_args_code pc (ctx.mapped.encoded .wrapper) (ctx.mapped.grants c .wrapper) ⟨rfl,rfl,rfl,trivial⟩

end Crypto.BlsFp2Sqrt.RISCV64
