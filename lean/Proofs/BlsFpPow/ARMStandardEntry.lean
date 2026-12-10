import Proofs.BlsFpPow.ARMStandardReturn
import Proofs.BlsFpPow.ARMInitialize

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpPow.ARM64 (fullStack localBase savedArea saved_base)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode enteredState frameMem enter_code writeWords_outside)
open Crypto.Kzg.FrInverse.ARM64 (subregion_member subregion_valid)
open Crypto.Poly1305.ARM64 (subImm run_append)

def capture : List Instr := saveCode 96#64 ++
  [subImm .sp .sp 816, move .x19 .x2, move .x20 .x1]

def captured (s : State) : State :=
  let saved := enteredState s 96#64
  let fields := ((saved.writeReg64 .sp (localBase s)).writeReg64 .x19 (s.readReg64 .x2)).writeReg64 .x20
    (s.readReg64 .x1)
  fields.setPC (s.pc + 40#64)

set_option maxRecDepth 20000 in
theorem capture_effect (s : State) (entryAlignment : s.spAligned = true)
    (savedAlignment : (s.sp - 96#64) &&& 15#64 = 0#64)
    (saveSlots : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded capture s = captured s := by
  rw [capture, run_append, enter_code _ _ entryAlignment savedAlignment saveSlots]
  simp (config := {decide := true}) [captured, localBase, enteredState, subImm, move, runDecoded,
    execInstWithSvc, execAddSubImm, execLogicalShift, evalLogical, evalAddSub, shiftVal, shift64,
    State.setMem, State.setPC, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x19, Reg.x20, Reg.x29,
    BitVec.add_assoc]
  rw [show 18446744073709550799#64 = ~~~(816#64) from rfl, addWithCarry64_sub, BitVec.sub_sub]
  rfl

structure Captured (s t : State) : Prop where
  stack : t.sp = localBase s
  memory : t.mem = frameMem s 96#64
  status : t.status = s.status
  pc : t.pc = s.pc + 40#64
  destination : t.readReg64 .x19 = s.readReg64 .x2
  exponent : t.readReg64 .x20 = s.readReg64 .x1
  input : t.readReg64 .x0 = s.readReg64 .x0

theorem captured_fields (s : State) : Captured s (captured s) := by
  constructor <;>
    simp (config := {decide := true}) [captured, enteredState, State.setMem, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
      Reg.x19, Reg.x20, Reg.x29]

theorem capture_bytes : Checked 0 capture := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem enter {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (captured c.cpu) ∧ WorkingMemory c (captured c.cpu) := by
  have valid : (savedArea c.cpu).Valid := subregion_valid c.validStack (by change 848 + 96 ≤ 944; decide)
  have aligned : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 :=
    Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.stackAligned) (by decide)
  have writes (i : Fin 12) : c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← saved_base]
    exact caller_region_write _ _ valid
      (fun p here => c.stackWrite p (subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) here))
      _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  have effect := capture_effect c.cpu c.stackAligned aligned writes
  have live : (runDecoded capture c.cpu).status = .Running := by rw [effect, (captured_fields c.cpu).status]; exact c.live
  obtain ⟨events, _, path⟩ := wrapper_fragment capture_bytes (by simpa using c.pc) c.wrapperLoaded live
  rw [effect] at path
  refine ⟨events, path, ⟨(captured_fields c.cpu).stack, ?_, ?_, ?_, ?_⟩⟩
  · intro p outside
    have outSaved : ¬(savedArea c.cpu).Contains p := fun h => outside
      (subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) h)
    rw [(captured_fields c.cpu).memory]
    unfold frameMem
    rw [← saved_base]
    exact writeWords_outside _ _ _ 12 _ (caller_outside_delta _ valid p outSaved)
  · intro p n read; exact linked_keeps_read path p n read
  · intro p n; exact linked_keeps_write path p n
  · intro p _; rw [(captured_fields c.cpu).memory]

end Crypto.BlsFpPow.ARM64.Standard
