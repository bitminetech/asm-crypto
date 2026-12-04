import Proofs.AES128GHASH.ARM64.Outer

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add carry64_sub_ge)

theorem empty_gate_effect (s : Arm64.State) :
    runDecoded emptyGate s = s.setPC (s.pc + if s.readReg64 .x3 = 0#64 then 0xa0#64 else 4#64) := by
  change runDecoded [.cbz .W64 false .x3 0xa0#64] s = _
  by_cases h : s.readReg64 .x3 = 0#64 <;>
    simp [runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg, h, Arm64.State.advancePC, Arm64.State.setPC]

theorem full_gate_effect (s : Arm64.State) :
    let out := runDecoded fullGate s
    out.pc = s.pc + (if 16 ≤ (s.readReg64 .x3).toNat then 44#64 else 8#64) ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
    ∀ reg, out.readReg64 reg = s.readReg64 reg := by
  have carry := carry64_sub_ge (s.readReg64 .x3) 16#64
  change (Arm64.AddWithCarry64 (s.readReg64 .x3) 18446744073709551599#64 true).2.c =
    decide (16 ≤ (s.readReg64 .x3).toNat) at carry
  rw [show fullGate = [.addSubImm .W64 .SUBS .xzr .x3 16#12 false, .bCond .CS 0x28#64] from rfl]
  simp [runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds,
    Arm64.State.readReg, Arm64.State.writeReg, carry, BitVec.add_assoc]
  all_goals split <;> simp_all [BitVec.add_assoc]

def writePair (s : Arm64.State) (p : BitVec 64) : Prop :=
  s.mem.canWrite p 8 = true ∧ s.mem.canWrite (p + 8#64) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem return_effect (s : Arm64.State) (write : writePair s (s.readReg64 .x0)) :
    let out := runDecoded returnCode s
    out.mem = (s.mem.write64 (s.readReg64 .x0) (Arm64.rev64 (rolling s).high)).write64
      (s.readReg64 .x0 + 8#64) (Arm64.rev64 (rolling s).low) ∧
    out.sp = s.sp + 16#64 ∧ out.status = s.status ∧ out.pc = s.readReg64 .lr := by
  obtain ⟨w0,w1⟩ := write
  change let out := runDecoded [.dataProc1 .W64 .REV .x4 .x4, .dataProc1 .W64 .REV .x5 .x5,
    .stp .W64 .x4 .x5 (.Offset .x0 0), .addSubImm .W64 .ADD .sp .sp 16#12 false, .ret .lr] s
    out.mem = (s.mem.write64 (s.readReg64 .x0) (Arm64.rev64 (s.readReg64 .x4))).write64
      (s.readReg64 .x0 + 8#64) (Arm64.rev64 (s.readReg64 .x5)) ∧
    out.sp = s.sp + 16#64 ∧ out.status = s.status ∧ out.pc = s.readReg64 .lr
  simp [Arm64.State.readReg64, Arm64.RegFile.read, Arm64.Reg.x0] at w0 w1
  simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.execStp,
    Arm64.execDataProc1, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.lr,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem, addWithCarry64_add, w0, w1]

#print axioms full_gate_effect
end AES128GHASH.ARM64
