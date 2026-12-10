import Proofs.BlsG1Neg.ARM64ActualCode
import Proofs.BlsG1Neg.ARM64Coordinate

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG1Neg.ARM64 (Word copyRegion WordGrants pairCode copiedPairs copyPairState pair_frame copy_pairs copy_pairs_memory)

def position (s : Arm64.State) : Arm64.State :=
  s.writeReg64 .x11 (s.readReg64 .x19 + 48#64) |>.writeReg64 .x12 s.sp |>.setPC (s.pc + 8#64)

theorem position_effect (s : Arm64.State) :
    runDecoded [.addSubImm .W64 .ADD .x11 .x19 48 false,
      .addSubImm .W64 .ADD .x12 .sp 0 false] s = position s := by
  simp (config := {decide := true}) [position, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read,
    Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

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
theorem stage_copy (s : Arm64.State)
    (srcValid : (copyRegion (s.readReg64 .x19 + 48#64) 3).Valid)
    (dstValid : (copyRegion s.sp 3).Valid)
    (disjoint : (copyRegion (s.readReg64 .x19 + 48#64) 3).Disjoint (copyRegion s.sp 3))
    (grants : WordGrants s.mem (s.readReg64 .x19 + 48#64) s.sp 6) :
    let out := runDecoded stage s
    out.mem = writeWords s.mem s.sp (fun i => s.mem.read64 (s.readReg64 .x19 + 48#64 + BitVec.ofNat 64 (8 * i))) 6 ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 32#64 ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 := by
  let initial := position s
  have src : initial.readReg64 .x11 = s.readReg64 .x19 + 48#64 := by
    simp (config := {decide := true}) [initial, position, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  have dst : initial.readReg64 .x12 = s.sp := by
    simp (config := {decide := true}) [initial, position, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  have correct := copy_pairs_memory 3 initial (by rwa [src]) (by rwa [dst]) (by rwa [src, dst])
  have scheduled : runDecoded stage s = copiedPairs 3 initial := by
    rw [show stage = [.addSubImm .W64 .ADD .x11 .x19 48 false,
      .addSubImm .W64 .ADD .x12 .sp 0 false] ++ pairCode 3 from rfl]
    rw [Crypto.Poly1305.ARM64.run_append, position_effect]
    exact copy_pairs 3 initial (by rwa [src, dst])
  rw [scheduled]
  obtain ⟨sp, status, pc, source, dest⟩ := copied_context 3 initial
  refine ⟨?_, sp, status, ?_, ?_, ?_⟩
  · rw [correct, src, dst]; rfl
  · rw [pc]; change s.pc + 8#64 + 24#64 = s.pc + 32#64; rw [BitVec.add_assoc]; rfl
  · rw [source]; simp (config := {decide := true}) [initial, position, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
  · rw [dest]; simp (config := {decide := true}) [initial, position, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

#print axioms stage_copy
end Crypto.BlsG1Neg.ARM64Actual
