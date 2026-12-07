import Proofs.P256PointAffine.X86EnterPower
import Proofs.Poly1305.X86CallerFrame
import Proofs.P256ModMul.X86Serial

namespace Crypto.P256.PointAffine.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution caller_leave_execution
  execute_append storeImmediate store_immediate_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory restoredState restored_stack_and_link restored_register restored_live)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (writeLimbs)

set_option maxRecDepth 16500
set_option maxHeartbeats 5000000

def openFrame (s : Cpu) : Cpu := execute (enter ++ savePointers) s

structure Opened (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 27#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 120#64
  output : t.regs.get .rbx = s.regs.get .rdi
  input : t.regs.get .rbp = s.regs.get .rsi
  pool : t.regs.get .r15 = s.rip + 0x628#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none

private theorem save_pointer_effect (s : Cpu) (live : s.ms = none) :
    execute savePointers s = { s with
      regs := ((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r15 (s.rip + 0x61a#64)
      rip := s.rip + 13#64 } := by
  have pool (t : Cpu) (liveT : t.ms = none) :
      step ⟨.lea .q .r15 {ripRel := true, disp := 0x60d#64}, 7⟩ t =
        withArgument t .r15 (t.rip + 7#64 + 0x60d#64) 7 := by
    simp [withArgument, X86.step, Cpu.stopped, liveT, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
      Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]
  simp (config := {decide := true}) only [savePointers, execute, List.foldl_cons, List.foldl_nil, move_state,
    pool, withArgument, live, Regs.get_set_ne, BitVec.add_assoc]
  rfl

theorem open_frame_effect (s : Cpu) (live : s.ms = none) : Opened s (openFrame s) := by
  let saved := enteredCaller s 72#64 4
  have savedState := entered_caller_state s 72#64 4
  have ready : saved.ms = none := savedState.1.trans live
  have frame : execute enter s = saved := caller_enter_execution s 72#64 4 live
  rw [openFrame, execute_append, frame, save_pointer_effect saved ready]
  have regs : saved.regs = s.regs.set .rsp (Crypto.Poly1305.X86_64.callerStack s 72#64) := savedState.2.2.1
  have atPointer : saved.rip = s.rip + 14#64 := savedState.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, savedState.2.2.2, ready⟩
  · change saved.rip + 13#64 = _
    rw [atPointer, BitVec.add_assoc]
    rfl
  · change (((saved.regs.set .rbx _).set .rbp _).set .r15 _).get .rsp = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub]
  · change (((saved.regs.set .rbx (saved.regs.get .rdi)).set .rbp _).set .r15 _).get .rbx = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change (((saved.regs.set .rbx _).set .rbp (saved.regs.get .rsi)).set .r15 _).get .rbp = _
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change (((saved.regs.set .rbx _).set .rbp _).set .r15 (saved.rip + 0x61a#64)).get .r15 = _
    rw [Regs.get_set_same, atPointer, BitVec.add_assoc]
    rfl

def ordinaryOne : Words := ⟨1, 0, 0, 0⟩

def seedFrame (s : Cpu) : Cpu := execute initializeOne s

structure Seeded (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 36#64
  registers : t.regs = s.regs
  memory : t.mem = writeLimbs s.mem (s.regs.get .rsp + 32#64) ordinaryOne
  live : t.ms = s.ms

theorem seed_frame_effect (s : Cpu) (live : s.ms = none) : Seeded s (seedFrame s) := by
  have shape : initializeOne = [storeImmediate .rsp 32 1 9, storeImmediate .rsp 40 0 9,
      storeImmediate .rsp 48 0 9, storeImmediate .rsp 56 0 9] := by decide +kernel
  constructor <;> simp (config := {decide := true}) [seedFrame, shape, execute, store_immediate_effect, live,
    writeLimbs, ordinaryOne, BitVec.add_assoc]

def closeFrame (s : Cpu) : Cpu := execute leave s

structure Closed (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp + 120#64)
  stack : t.regs.get .rsp = s.regs.get .rsp + 128#64
  registers : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
    s.mem.readSize .q (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 (8 * (5 - i.val)))
  memory : t.mem = s.mem
  live : t.ms = s.ms

theorem close_frame_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 120#64)) = true) : Closed s (closeFrame s) := by
  rw [closeFrame, leave, caller_leave_execution _ _ _ live (by simpa [BitVec.add_assoc] using target)]
  obtain ⟨sp, pc, mem⟩ := restored_stack_and_link s 72#64 4
  exact ⟨by simpa [BitVec.add_assoc] using pc, by simpa [BitVec.add_assoc] using sp,
    restored_register _ _ _, mem, restored_live _ _ _⟩

end Crypto.P256.PointAffine.X86_64
