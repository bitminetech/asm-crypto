import Proofs.BlsG1Neg.ARM64ActualInput
import Proofs.BlsG1Neg.ARM64Frame

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals leave_caller run_append)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsG1Neg.ARM64 (Word returnStatus status_effect)

private def restoreRegs (s : Arm64.State) : Arm64.State :=
  let load (st : Arm64.State) (reg : Arm64.Reg) (disp : Word) :=
    st.writeReg64 reg (s.mem.read64 (s.sp + disp))
  let st := load (load s .x21 32#64) .x22 40#64
  let st := load (load st .x19 16#64) .x20 24#64
  load (load st .x29 0#64) .lr 8#64

private def restoreState (s : Arm64.State) (frame : Word) : Arm64.State :=
  ((restoreRegs s).writeReg64 .sp (s.sp + frame)).setPC (s.mem.read64 (s.sp + 8#64))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem return_code (s : Arm64.State)
    (aligned : s.spAligned = true)
    (canRead : ∀ i : Fin 6, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded restores s = restoreState s 48#64 := by
  have r0 : s.mem.canRead s.sp 8 = true := by simpa using canRead ⟨0, by decide⟩
  have r1 : s.mem.canRead (s.sp + 8#64) 8 = true := canRead ⟨1, by decide⟩
  have r2 : s.mem.canRead (s.sp + 16#64) 8 = true := canRead ⟨2, by decide⟩
  have r3 : s.mem.canRead (s.sp + 24#64) 8 = true := canRead ⟨3, by decide⟩
  have r4 : s.mem.canRead (s.sp + 32#64) 8 = true := canRead ⟨4, by decide⟩
  have r5 : s.mem.canRead (s.sp + 40#64) 8 = true := canRead ⟨5, by decide⟩
  simp (config := { decide := true, maxDischargeDepth := 64 }) [restores, Crypto.HMACSHA256.ARM64.restoreCode, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.State.writeReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, BitVec.add_assoc,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29, Arm64.Reg.lr,
    aligned, r0, r1, r2, r3, r4, r5, restoreState, restoreRegs]
  simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29, Arm64.Reg.lr]


def complete (s : Arm64.State) := runDecoded afterCall (afterFp s)

structure ReturnGrants (initial ready : Arm64.State) : Prop where
  stack : ready.sp = initial.sp - 96#64
  aligned : ((ready.sp + 48#64) &&& 15#64 == 0#64) = true
  read : ∀ i : Fin 6, ready.mem.canRead (ready.sp + 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saved : ∀ i : Fin 6, ready.mem.read64 (ready.sp + 48#64 + BitVec.ofNat 64 (8 * i.val)) =
    initial.readReg64 (savedRegister i.val)

set_option maxRecDepth 8192 in
private theorem restored_register (s : Arm64.State) (i : Fin 6) :
    (restoreState s 48#64).readReg64 (savedRegister i.val) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> simp (config := {decide := true}) [
    restoreState, restoreRegs, savedRegister, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x29, Arm64.Reg.lr,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem return_effect (initial ready : Arm64.State) (g : ReturnGrants initial ready) :
    let out := runDecoded afterCall ready
    out.readReg64 .x0 = 0#64 ∧ out.pc = initial.readReg64 .lr ∧ out.sp = initial.sp ∧
      out.status = ready.status ∧ out.mem = ready.mem ∧
      ∀ i : Fin 6, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val) := by
  have code : afterCall = [.moveWide .W64 .MOVZ .x0 0 0] ++ [Crypto.Poly1305.ARM64.addImm .sp .sp 48] ++ restores := rfl
  rw [code, run_append, run_append, status_effect]
  have release : runDecoded [Crypto.Poly1305.ARM64.addImm .sp .sp 48] (returnStatus ready) =
      releaseLocals (returnStatus ready) 48 :=
    Crypto.Poly1305.ARM64.release_locals _ _
  let released := releaseLocals (returnStatus ready) 48
  have a : released.spAligned = true := g.aligned
  have rd (i : Fin 6) : released.mem.canRead (released.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    g.read i
  rw [release, return_code released a rd]
  refine ⟨?_, g.saved 1, ?_, rfl, rfl, ?_⟩
  · simp (config := {decide := true}) [released, returnStatus, releaseLocals, restoreState, restoreRegs,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  · change ready.sp + 48#64 + 48#64 = initial.sp
    rw [g.stack]
    bv_decide

  · intro i
    exact (restored_register released i).trans (g.saved i)

#print axioms return_effect
end Crypto.BlsG1Neg.ARM64Actual
