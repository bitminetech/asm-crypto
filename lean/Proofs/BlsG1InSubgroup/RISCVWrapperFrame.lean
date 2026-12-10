import Proofs.BlsG1InSubgroup.RISCVWrapperCode
import Proofs.AES128CTR.RISCV64CallerData

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core DataGrants data_grants_append caller_enter_data caller_leave_data)
open Crypto.Poly1305.RISCV64 (scalar execute callerEnter callerLeave frameSlotAddress
  caller_return_slot caller_return_memory caller_return_stack caller_return_pc
  caller_enter_execution reservedStack savedBase savedOffset execute_append)

private def capturePointers : List Crypto.Poly1305.RISCV64.Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2]

theorem capture_code : wrapperSpan 0 16 = ((callerEnter 336) ++ capturePointers).map Op.core := by
  decide +kernel

theorem release_code : wrapperSpan 112 15 = (callerLeave 336).map Op.core := by
  decide +kernel

theorem capture_pointers (s : CPU) :
    let out := execute capturePointers s
    out.reg 9 = s.reg 10 ∧ out.reg 18 = s.reg 11 ∧ out.reg 2 = s.reg 2 ∧ out.mem = s.mem ∧
      out.pc = s.pc + 4#64 := by
  simp [execute, capturePointers, scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, reg_put, reg_advance, Crypto.RISCV64.pc_advance, BitVec.add_assoc]
  rfl

structure CaptureEffect (s t : CPU) : Prop where
  point : t.reg 9#5 = s.reg 10#5
  destination : t.reg 18#5 = s.reg 11#5
  stack : t.reg 2#5 = s.reg 2#5 - 448#64
  pc : t.pc = s.pc + 32#64
  memory : t.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (savedBase s)
    (fun i => s.reg (frameSlot i).register) 13

theorem capture_effect (s : CPU) : CaptureEffect s (runDecoded (wrapperSpan 0 16) s) := by
  rw [capture_code,run_core,execute_append]
  let saved := execute (callerEnter 336) s
  obtain ⟨regs,pc,mem⟩ := caller_enter_execution s 336
  have reg (r : BitVec 5) : saved.reg r = (s.put 2#5 (reservedStack s 336)).reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show saved.regs = _ from regs]
  obtain ⟨point,destination,sp,memory,position⟩ := capture_pointers saved
  refine ⟨?_,?_,?_,?_,memory.trans mem⟩
  · exact point.trans ((reg 10#5).trans (by simp [reg_put]))
  · exact destination.trans ((reg 11#5).trans (by simp [reg_put]))
  · exact sp.trans ((reg 2#5).trans (by simp [reg_put,reservedStack]))
  · rw [position,show saved.pc = _ from pc,BitVec.add_assoc]
    rfl

theorem capture_grants (s : CPU)
    (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 336 + savedOffset 336 slot) .double).permitted s.mem = true) :
    DataGrants (wrapperSpan 0 16) s := by
  rw [capture_code,List.map_append,data_grants_append]
  exact ⟨caller_enter_data s 336 grant,⟨rfl,rfl,True.intro⟩⟩

theorem release_grants (s : CPU)
    (grant : ∀ slot ∈ frameSlots,
      (Access.read (frameSlotAddress 336 s slot) .double).permitted s.mem = true) :
    DataGrants (wrapperSpan 112 15) s := by
  rw [release_code]
  exact caller_leave_data s 336 grant

theorem release_effect (s : CPU) :
    let out := runDecoded (wrapperSpan 112 15) s
    out.mem = s.mem ∧ out.reg 2 = s.reg 2 + 448#64 ∧
      out.pc = s.mem.read64 (s.reg 2 + 336#64) &&& ~~~(1 : Addr) ∧
      ∀ slot : FrameSlot, slot ∈ frameSlots →
        out.reg slot.register = s.mem.read64 (frameSlotAddress 336 s slot) := by
  rw [release_code, run_core]
  exact ⟨caller_return_memory 336 s, caller_return_stack 336 s, caller_return_pc 336 s,
    caller_return_slot 336 s⟩

#print axioms capture_grants
#print axioms release_grants
#print axioms capture_effect
#print axioms capture_code
#print axioms capture_pointers
#print axioms release_effect

end Crypto.BlsG1InSubgroup.RISCV64
