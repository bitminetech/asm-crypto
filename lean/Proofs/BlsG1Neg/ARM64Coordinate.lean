import Proofs.BlsG1Neg.ARM64CopyMemory
import Proofs.Poly1305.ARM64Init

namespace Crypto.BlsG1Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords)

def position (s : Arm64.State) (offset : BitVec 12) : Arm64.State :=
  s.writeReg64 .x11 (s.readReg64 .x19 + offset.zeroExtend 64)
    |>.writeReg64 .x12 (s.readReg64 .x20 + offset.zeroExtend 64)
    |>.setPC (s.pc + 8#64)

theorem position_effect (s : Arm64.State) (offset : BitVec 12) :
    runDecoded [.addSubImm .W64 .ADD .x11 .x19 offset false,
      .addSubImm .W64 .ADD .x12 .x20 offset false] s = position s offset := by
  simp (config := {decide := true}) [position, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read,
    Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem copy_partition (offset : BitVec 12) :
    copyCoordinate offset = [.addSubImm .W64 .ADD .x11 .x19 offset false,
      .addSubImm .W64 .ADD .x12 .x20 offset false] ++ pairCode 3 := rfl

private theorem copied_context (count : Nat) (s : Arm64.State) :
    let out := copiedPairs count s
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + BitVec.ofNat 64 (8 * count) ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 := by
  induction count generalizing s with
  | zero => simp [copiedPairs]
  | succ n ih =>
    obtain ⟨sp, status, pc, src, dst⟩ := ih (copyPairState s)
    obtain ⟨frame, live, site⟩ := pair_frame s
    have reg₁ : (copyPairState s).readReg64 .x19 = s.readReg64 .x19 := by
      simp (config := {decide := true}) [copyPairState, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.State.setMem, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
    have reg₂ : (copyPairState s).readReg64 .x20 = s.readReg64 .x20 := by
      simp (config := {decide := true}) [copyPairState, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.State.setMem, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
    change (copiedPairs n (copyPairState s)).sp = _ ∧ _
    refine ⟨sp.trans frame, status.trans live, ?_, src.trans reg₁, dst.trans reg₂⟩
    change (copiedPairs n (copyPairState s)).pc = _
    rw [pc, site, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm (8#64)]

set_option maxRecDepth 8192 in
theorem copy_coordinate (s : Arm64.State) (offset : BitVec 12)
    (srcValid : (copyRegion (s.readReg64 .x19 + offset.zeroExtend 64) 3).Valid)
    (dstValid : (copyRegion (s.readReg64 .x20 + offset.zeroExtend 64) 3).Valid)
    (disjoint : (copyRegion (s.readReg64 .x19 + offset.zeroExtend 64) 3).Disjoint
      (copyRegion (s.readReg64 .x20 + offset.zeroExtend 64) 3))
    (grants : WordGrants s.mem (s.readReg64 .x19 + offset.zeroExtend 64)
      (s.readReg64 .x20 + offset.zeroExtend 64) 6) :
    let src := s.readReg64 .x19 + offset.zeroExtend 64
    let dst := s.readReg64 .x20 + offset.zeroExtend 64
    let out := runDecoded (copyCoordinate offset) s
    out.mem = writeWords s.mem dst (fun i => s.mem.read64 (src + BitVec.ofNat 64 (8 * i))) 6 ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 32#64 ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 := by
  let initial := position s offset
  have src : initial.readReg64 .x11 = s.readReg64 .x19 + offset.zeroExtend 64 := by
    simp (config := {decide := true}) [initial, position, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  have dst : initial.readReg64 .x12 = s.readReg64 .x20 + offset.zeroExtend 64 := by
    simp (config := {decide := true}) [initial, position, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  have correct := copy_pairs_memory 3 initial (by rwa [src]) (by rwa [dst]) (by rwa [src, dst])
  have scheduled : runDecoded (copyCoordinate offset) s = copiedPairs 3 initial := by
    rw [copy_partition]
    rw [Crypto.Poly1305.ARM64.run_append]
    change runDecoded (pairCode 3) (runDecoded _ s) = _
    rw [position_effect]
    exact copy_pairs 3 initial (by rwa [src, dst])
  rw [scheduled]
  obtain ⟨sp, status, pc, source, dest⟩ := copied_context 3 initial
  refine ⟨?_, sp, status, ?_, ?_, ?_⟩
  · rw [correct, src, dst]
    rfl
  · rw [pc]
    change s.pc + 8#64 + 24#64 = s.pc + 32#64
    rw [BitVec.add_assoc]
    rfl
  · rw [source]
    simp (config := {decide := true}) [initial, position, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  · rw [dest]
    simp (config := {decide := true}) [initial, position, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

end Crypto.BlsG1Neg.ARM64
