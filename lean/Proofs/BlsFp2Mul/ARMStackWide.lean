import Proofs.BlsFp2Mul.ARMCanonical

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul.ARM64 (sbcs)
open Crypto.BlsFpMul.ARM64 (pstate_write pstate_after_advance pstate_after_set)

abbrev ReadWords (mem : Arm64.Memory) (base : Word) (n : Nat) : Prop :=
  ∀ i, i < n → mem.canRead (base + BitVec.ofNat 64 (8*i)) 8 = true

abbrev WriteWords (mem : Arm64.Memory) (base : Word) (n : Nat) : Prop :=
  ∀ i, i < n → mem.canWrite (base + BitVec.ofNat 64 (8*i)) 8 = true

def readWords (mem : Arm64.Memory) (base : Word) (n : Nat) : List Word :=
  (List.range n).map (fun i => mem.read64 (base + BitVec.ofNat 64 (8*i)))

theorem range_twelve : List.range 12 = [0,1,2,3,4,5,6,7,8,9,10,11] := rfl

set_option maxRecDepth 22000 in
set_option maxHeartbeats 14000000 in
theorem load_wide (s : Arm64.State) (off : Nat) (aligned : s.sp &&& 15#64 = 0#64)
    (reads : ReadWords s.mem (s.sp + BitVec.ofNat 64 off) 12) :
    let out := runDecoded (stackLoadWide off) s
    wideWords out 0 = readWords s.mem (s.sp + BitVec.ofNat 64 off) 12 ∧ Stable s out := by
  have h0 := reads 0 (by decide)
  have h1 := reads 1 (by decide)
  have h2 := reads 2 (by decide)
  have h3 := reads 3 (by decide)
  have h4 := reads 4 (by decide)
  have h5 := reads 5 (by decide)
  have h6 := reads 6 (by decide)
  have h7 := reads 7 (by decide)
  have h8 := reads 8 (by decide)
  have h9 := reads 9 (by decide)
  have h10 := reads 10 (by decide)
  have h11 := reads 11 (by decide)
  simp [BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [stackLoadWide, indices, lane, wideRegisters, wideWords, readWords, range_twelve, ldp,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.State.spAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
      Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, aligned,
      BitVec.ofNat_add, BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x27, Arm64.Reg.lr]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 28000000 in
theorem subtract_wide (s : Arm64.State) (off : Nat) (aligned : s.sp &&& 15#64 = 0#64)
    (reads : ReadWords s.mem (s.sp + BitVec.ofNat 64 off) 12) :
    let out := runDecoded (stackSubtractWide off) s
    let diff := subtractWords (wideWords s 0) (readWords s.mem (s.sp + BitVec.ofNat 64 off) 12) false
    wideWords out 0 = diff.1 ∧ out.pstate.c = !diff.2 ∧ Stable s out := by
  have h0 := reads 0 (by decide)
  have h1 := reads 1 (by decide)
  have h2 := reads 2 (by decide)
  have h3 := reads 3 (by decide)
  have h4 := reads 4 (by decide)
  have h5 := reads 5 (by decide)
  have h6 := reads 6 (by decide)
  have h7 := reads 7 (by decide)
  have h8 := reads 8 (by decide)
  have h9 := reads 9 (by decide)
  have h10 := reads 10 (by decide)
  have h11 := reads 11 (by decide)
  simp [BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [stackSubtractWide, subtractPair, indices, lane, wideRegisters, wideWords, readWords, range_twelve, ldp,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.State.spAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
      Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, aligned,
      BitVec.ofNat_add, BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x27, Arm64.Reg.lr,
      Arm64.execAddSubCarry, Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      subs, sbcs, subtractWords, sub_result, sub_carry, pstate_write, pstate_after_advance, pstate_after_set]

end Crypto.BlsFp2Mul.ARM64
