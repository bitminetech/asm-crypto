import Proofs.BlsG1Add.X86SelectEffect
import Proofs.BlsG1Add.X86ADXFragments

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def cursorCode : List Instr :=
  [⟨.bin .add .q (.reg .rdi) (.imm 8),4⟩, ⟨.bin .sub .q (.reg .r14) (.imm 1),4⟩,
    ⟨.jcc .ne (-72#64),2⟩]

theorem cursor_code : checkedLoop = storeSequence ++ cursorCode := rfl

structure CursorEffect (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  cursor : t.regs.get .rdi = s.regs.get .rdi+8#64
  counter : t.regs.get .r14 = s.regs.get .r14-1#64
  live : t.ms = none
  pc : t.rip = if s.regs.get .r14 = 1#64 then s.rip+10#64 else s.rip-62#64
  saved : ∀ r : GPR, r ≠ .rdi → r ≠ .r14 → t.regs.get r = s.regs.get r

private theorem decremented_zero (x : Val) : x-1#64 = 0#64 ↔ x = 1#64 := by bv_omega

theorem cursor_add (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rdi) (.imm 8),4⟩ s =
      {s with
        regs := s.regs.set .rdi (s.regs.get .rdi+8#64)
        rip := s.rip+4#64
        flags := Flags.add .q (s.regs.get .rdi) 8#64 s.flags} := by
  simp [step,Op.lockIllegal,X86.Operand.locked,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Value.trunc_q,Value.writeView_q,wellFormed2,
    X86.Operand.isMem,Flags.addResult,Flags.subResult]

theorem cursor_sub (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .r14) (.imm 1),4⟩ s =
      {s with
        regs := s.regs.set .r14 (s.regs.get .r14-1#64)
        rip := s.rip+4#64
        flags := Flags.sub .q (s.regs.get .r14) 1#64 s.flags} := by
  simp [step,Op.lockIllegal,X86.Operand.locked,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Value.trunc_q,Value.writeView_q,wellFormed2,
    X86.Operand.isMem,Flags.addResult,Flags.subResult]

private theorem cursor_jump (s : Cpu) (live : s.ms = none) (safe : canonical (s.rip-70#64) = true) :
    step ⟨.jcc .ne (-72#64),2⟩ s = {s with rip := if s.flags.zf then s.rip+2#64 else s.rip-70#64} := by
  have canonicalTarget : canonical (s.rip+18446744073709551546#64) = true := by
    rw [← show s.rip-70#64 = s.rip+18446744073709551546#64 by bv_omega]
    exact safe
  cases z : s.flags.zf <;> simp [step,Cpu.stopped,live,Cc.eval,Cpu.setRip,Cpu.setRipChecked,z,
    BitVec.sub_eq_add_neg,BitVec.add_assoc,canonicalTarget]

theorem cursor_effect (s : Cpu) (live : s.ms = none) (safe : canonical (s.rip-62#64) = true) : CursorEffect s (execute cursorCode s) := by
  change CursorEffect s (step ⟨.jcc .ne (-72#64),2⟩
    (step ⟨.bin .sub .q (.reg .r14) (.imm 1),4⟩ (step ⟨.bin .add .q (.reg .rdi) (.imm 8),4⟩ s)))
  simp (disch := assumption) only [cursor_add,cursor_sub]
  have target : canonical (s.rip+4#64+4#64-70#64) = true := by
    rw [show s.rip+4#64+4#64-70#64 = s.rip-62#64 by bv_omega]
    exact safe
  simp (disch := first | exact live | exact target) only [cursor_jump]
  refine ⟨rfl,?_,?_,live,?_,?_⟩
  · simp [Regs.get_set_ne,Regs.get_set_same]
  · simp [Regs.get_set_ne,Regs.get_set_same]
  · simp [Regs.get_set_ne,Flags.sub,Flags.fromResult,Value.isZero,Value.trunc_q,Flags.subResult,
      BitVec.add_assoc]
    simp only [decremented_zero]
    rw [show s.rip+8#64-70#64 = s.rip-62#64 by bv_omega]
  · intro r a b
    simp [Regs.get_set_ne,Ne.symm a,Ne.symm b]

theorem store_stable (s : Cpu) (live : s.ms = none) :
    let t := execute storeSequence s
    t.ms = none ∧ t.rip = s.rip+62#64 ∧
      ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r := by
  rw [store_sequence_code]
  simp only [execute_append,execute_single]
  simp (disch := first | solve_by_elim | decide) only
    [load_candidates,tested_move,overwrite_effect,index_store]
  refine ⟨live,?_,?_⟩
  · simp only [BitVec.add_assoc]
    rfl
  · intro r a b c
    simp [Regs.get_set_ne,Ne.symm a,Ne.symm b,Ne.symm c]

structure SelectionStep (s t : Cpu) : Prop where
  memory : t.mem = s.mem.writeSize .q (cursorAddress s .r12 0) (tracedWord s)
  counter : t.regs.get .r14 = s.regs.get .r14-1#64
  cursor : t.regs.get .rdi = s.regs.get .rdi+8#64
  live : t.ms = none
  pc : t.rip = if s.regs.get .r14 = 1#64 then s.rip+72#64 else s.rip
  preserved : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → r ≠ .r14 →
    t.regs.get r = s.regs.get r

theorem selection_step (s : Cpu) (live : s.ms = none) (safe : canonical s.rip = true) : SelectionStep s (execute checkedLoop s) := by
  let u := execute storeSequence s
  obtain ⟨running, position, stable⟩ := store_stable s live
  have valid : canonical (u.rip-62#64) = true := by rw [position,BitVec.add_sub_cancel]; exact safe
  have after := cursor_effect u running valid
  rw [cursor_code,execute_append]
  refine ⟨after.memory.trans (word_result s live), ?_,?_,after.live,?_,
    fun r a b c d e => (after.saved r d e).trans (stable r a b c)⟩
  · rw [after.counter,stable _ (by decide) (by decide) (by decide)]
  · rw [after.cursor,stable _ (by decide) (by decide) (by decide)]
  · rw [after.pc,position,stable _ (by decide) (by decide) (by decide)]
    simp [BitVec.add_assoc,BitVec.add_sub_cancel]

theorem selector_loop_fragment : checkSelector 551 checkedLoop = true := by decide +kernel

end Crypto.BlsG1Add.Standard.X86_64.ADX
