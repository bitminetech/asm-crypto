import Proofs.BlsFinalExponentiation.ARMFinish

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Arm64 (State)

variable {base : Word}

def failed : Arm64.Instr := .moveWide .W64 .MOVZ .x0 1 0
def skip : Arm64.Instr := .b 304

def shortTrace (base sp : Word) : List InstructionObservation :=
  [⟨base + 40#64,base + 44#64,sp - 96#64,sp - 96#64,[]⟩,
   ⟨base + 44#64,base + 348#64,sp - 96#64,sp - 96#64,[]⟩]

theorem short_path (c : Invocation base) {s : State} (g : Guard c s) (small : c.size < needed) :
    ∃ t, AtRestore c t (guardTrace base c.cpu.sp (c.cpu.readReg64 .x1) c.size ++ shortTrace base c.cpu.sp) := by
  let u := execute failed s
  let t := execute skip u
  have first : s.pc = base + BitVec.ofNat 64 40 := by
    rw [g.pc, distance, if_neg (Nat.not_le.mpr small), BitVec.add_assoc]
    rfl
  have second : u.pc = base + BitVec.ofNat 64 44 := by
    change s.pc + 4#64 = _
    rw [first,BitVec.add_assoc]
    rfl
  have last : t.pc = base + 348#64 := by
    change u.pc + 304#64 = _
    rw [second,BitVec.add_assoc]
    rfl
  have code := g.path.keeps_code (c.loaded .wrapper)
  have left := wrapper_step (op := failed) first (by decide) g.live code
    fragments.2.2.1 (.localStep (by decide)) g.live
  have right := wrapper_step (op := skip) second (by decide) g.live code
    fragments.2.2.2.1 (.localStep (by decide)) g.live
  have events : [instructionObservation failed s] ++ [instructionObservation skip u] =
      shortTrace base c.cpu.sp := by
    change [InstructionObservation.mk s.pc u.pc s.sp s.sp [],
      InstructionObservation.mk u.pc t.pc s.sp s.sp []] = _
    rw [first,second,last,g.sp]
    rfl
  have outside (p : Word) (held : ¬(saves c.cpu).Contains p) : t.mem.cells p = c.cpu.mem.cells p := by
    change s.mem.cells p = _
    rw [g.memory]
    exact c.saved p held
  have keep := decoded_register_frame (fun n => n == 18) [failed,skip] s (by decide +kernel)
  refine ⟨t,?_,last,g.sp,g.live,fun p _ => congrArg (fun m => Arm64.Memory.cells m p) g.memory,
    g.platform.trans ⟨keep.regs 18#5 (by decide),keep.vectors,keep.fpsr,keep.threadPointer⟩,?_,?_⟩
  · rw [← events]
    exact g.path.append (left.append right)
  · refine ⟨?_,fun impossible => False.elim (Nat.not_le.mpr small impossible),?_⟩
    · change 1#64 = status c.size
      rw [status,if_neg (Nat.not_le.mpr small)]
    · intro _ p hit
      apply outside
      intro saved
      have stk := c.save_inside p saved
      exact hit.elim (fun dst => c.stackOutput p ⟨stk,dst⟩) (fun work => c.stackWork p ⟨stk,work⟩)
  · exact fun p away => outside p (fun hit => away (.inl (c.save_inside p hit)))

end Crypto.BlsFinalExponentiation.ARM64
