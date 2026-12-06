import Proofs.Ed25519ScalarReduce.ARMGrants
import Proofs.Ed25519ScalarReduce.ARMMemory

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside)
open Crypto.Poly1305.ARM64 (callerEnter reserveLocals run_append)

def savedFrame (s : Arm64.State) : Region := ⟨s.sp - 96, 96⟩

theorem saved_frame_slice (s : Arm64.State) :
    savedFrame s = regionSlice (localsRegion s) 128 96 := by
  symm
  exact stackRegion_slice s.sp 224 128 96 (by decide)

def beforeCopy (s : Arm64.State) := runDecoded capturePointers (runDecoded (callerEnter 128) s)

theorem Invocation.before_copy_pointer {base : Addr} (call : Invocation base) :
    let captured := beforeCopy call.cpu
    captured.readReg64 .x0 = call.cpu.readReg64 .x0 ∧
      captured.readReg64 .x19 = call.cpu.readReg64 .x1 ∧
      captured.readReg64 .x20 = (poolRegion base).base ∧
      captured.readReg64 .x15 = (localsRegion call.cpu).base ∧
      captured.sp = (localsRegion call.cpu).base ∧ captured.pc = base + 44 ∧
      captured.mem = frameMem call.cpu 96 ∧ captured.status = .Running := by
  simp only [beforeCopy, call.capture_frame]
  let entered := reserveLocals (enteredState call.cpu 96) 128
  have cursor : entered.pc = base + 32 := by
    change call.cpu.pc + 28#64 + 4#64 = _
    rw [call.entry, BitVec.add_assoc]
    rfl
  have capture := capture_effect base entered cursor
  have stack : entered.sp = (localsRegion call.cpu).base := by
    change call.cpu.sp - 96#64 - 128#64 = call.cpu.sp - 224#64
    bv_omega
  exact ⟨capture.input, capture.output, capture.modulus, capture.locals.trans stack,
    capture.stack.trans stack, capture.pc, capture.memory, capture.status.trans call.live⟩

theorem Invocation.before_copy_shared {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬ (localsRegion call.cpu).Contains p) :
    (beforeCopy call.cpu).mem.cells p = call.cpu.mem.cells p := by
  have valid : (savedFrame call.cpu).Valid := by
    rw [saved_frame_slice]
    exact regionSlice_valid _ _ _ call.stack.valid (by change 128 + 96 ≤ 224; decide)
  have saved : ¬ (savedFrame call.cpu).Contains p := by
    intro hit
    apply outside
    rw [saved_frame_slice] at hit
    exact regionSlice_inside _ _ _ call.stack.valid (by change 128 + 96 ≤ 224; decide) p hit
  have separation := caller_outside_delta _ valid p saved
  rw [call.before_copy_pointer.2.2.2.2.2.2.1]
  exact writeWords_outside _ _ _ 12 p separation

end Crypto.Ed25519.ScalarReduce.ARM64
