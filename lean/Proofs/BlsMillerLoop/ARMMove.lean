import Proofs.BlsMillerLoop.ARMWord

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12CyclotomicPow.ARM64 (again one_move moveEvents)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)
open Crypto.Poly1305.ARM64 (run_append addImm)

def fromReg (sq : Bool) := if sq then Reg.x22 else Reg.x11
def copyKeep (n : Nat) : Bool := n == 11 || decide (18 ≤ n)

theorem copy_registers (s : Arm64.State) (ops : List Instr)
    (safe : ops.all (preservesRegisters copyKeep) = true) :
    let t := runDecoded ops s
    Carried s t ∧ t.readReg64 .x11 = s.readReg64 .x11 := by
  have h := decoded_register_frame copyKeep ops s safe
  exact ⟨⟨h.regs 19 rfl,h.regs 22 rfl,h.regs 25 rfl,
    h.regs 20 rfl,h.regs 21 rfl,h.regs 23 rfl,
    h.regs 24 rfl,h.regs 26 rfl,h.regs 18 rfl,
    h.regs 27 rfl,h.regs 28 rfl,h.regs 29 rfl,
    h.vectors,h.fpsr,h.threadPointer⟩,h.regs 11 rfl⟩

theorem move_word (sq : Bool) (s : Arm64.State) (i : Fin 72)
    (idx : s.readReg64 .x9 = BitVec.ofNat 64 (8 * i.val))
    (read : s.mem.canRead (s.readReg64 (fromReg sq) + s.readReg64 .x9) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x19 + s.readReg64 .x9) 8 = true) :
    let mid := runDecoded (copyBody sq) s
    let t := runDecoded [again] mid
    mid.status = s.status ∧ t.status = s.status ∧ mid.pc = s.pc+16#64 ∧
    t.pc = (if i.val+1 = 72 then s.pc+20#64 else s.pc) ∧
    t.mem = s.mem.write64 (s.readReg64 .x19 + s.readReg64 .x9)
      (s.mem.read64 (s.readReg64 (fromReg sq) + s.readReg64 .x9)) ∧
    t.readReg64 .x9 = BitVec.ofNat 64 (8 * (i.val+1)) ∧ t.sp = s.sp ∧
    decodedEvents (copyBody sq) s ++ [instructionObservation again mid] =
      moveEvents s.pc s.sp (s.readReg64 (fromReg sq)) (s.readReg64 .x19) (s.readReg64 .x9) (i.val+1 == 72) := by
  cases sq
  · exact one_move s i idx read write
  · exact square_move s i idx read write

def cycle (sq : Bool) (s : Arm64.State) := runDecoded [again] (runDecoded (copyBody sq) s)

theorem cycle_saved (sq : Bool) (s : Arm64.State) :
    Carried s (cycle sq s) ∧
      (cycle sq s).readReg64 (fromReg sq) = s.readReg64 (fromReg sq) := by
  have ok : (copyBody sq ++ [again]).all (preservesRegisters copyKeep) = true := by
    cases sq <;> decide +kernel
  have h := copy_registers s _ ok
  rw [run_append] at h
  refine ⟨h.1,?_⟩
  cases sq
  · exact h.2
  · exact h.1.x22

variable {s : Arm64.State} {b : Buffers}

theorem set_copy (a : Pointers b s) (sq : Bool) :
    let t := runDecoded (copyStart sq) s
    t.readReg64 (fromReg sq) = b.src sq ∧ t.readReg64 .x9 = 0#64 ∧
      t.pc = s.pc + (if sq then 4#64 else 8#64) ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.status = s.status ∧ Carried s t := by
  have safe : (copyStart sq).all (preservesRegisters (fun n => decide (18 ≤ n))) = true := by
    cases sq <;> decide +kernel
  have h := decoded_register_frame _ _ s safe
  refine ⟨?_,?_,?_,?_,?_,?_,⟨h.regs 19 rfl,h.regs 22 rfl,h.regs 25 rfl,
    h.regs 20 rfl,h.regs 21 rfl,h.regs 23 rfl,
    h.regs 24 rfl,h.regs 26 rfl,h.regs 18 rfl,
    h.regs 27 rfl,h.regs 28 rfl,h.regs 29 rfl,
    h.vectors,h.fpsr,h.threadPointer⟩⟩
  all_goals cases sq <;> simp (config := {decide := true}) [fromReg,copyStart,runDecoded,addImm,
    execInstWithSvc,execMoveWide,execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,addWithCarry64_add,BitVec.add_assoc,
    Buffers.src,Buffers.temp,← a.work]

#print axioms copy_registers
#print axioms move_word
#print axioms cycle_saved
#print axioms set_copy

end Crypto.BlsMillerLoop.ARM64
