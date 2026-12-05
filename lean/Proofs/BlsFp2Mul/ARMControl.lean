import Proofs.BlsFp2Mul.ARMTrace
import Proofs.BlsFp2Mul.ARMWideCode

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (localInstruction sequential local_running_before linear_pc)

theorem block_straight (ops : List Arm64.Instr) (s : Arm64.State)
    (localForm : ops.all localInstruction = true) (linear : ops.all sequential = true)
    (running : (runDecoded ops s).status = .Running) :
    (runDecoded ops s).pc = s.pc + BitVec.ofNat 64 (4 * ops.length) := by
  induction ops generalizing s with
  | nil => simp [runDecoded]
  | cons op tail ih =>
    let mid := Arm64.execInstWithSvc Arm64.noSyscalls op s
    have mid_running (code : List Arm64.Instr) (initial : Arm64.State)
        (h : code.all localInstruction = true) (fin : (runDecoded code initial).status = .Running) :
        initial.status = .Running := by
      induction code generalizing initial with
      | nil => exact fin
      | cons i rest hrest =>
        simp only [List.all_cons, Bool.and_eq_true] at h
        exact local_running_before i h.1 initial (hrest _ h.2 fin)
    simp only [List.all_cons, Bool.and_eq_true] at localForm linear
    have nextRunning : mid.status = .Running := mid_running tail mid localForm.2 running
    have pc : mid.pc = s.pc + 4#64 := linear_pc op linear.1 s nextRunning
    change (runDecoded tail mid).pc = _
    rw [ih mid localForm.2 linear.2 running, pc, List.length_cons, Nat.mul_add, BitVec.ofNat_add]
    simp [BitVec.add_assoc, BitVec.add_comm (4#64)]

def loadModulus : List Arm64.Instr :=
  [.adr false .x27 (BitVec.ofNat 64 (arm64ModulusOffset - 509*4))]

set_option maxRecDepth 33000 in
set_option maxHeartbeats 18000000 in
theorem exact_load_modulus : window 509 510 = loadModulus := by decide +kernel

theorem modulus_address (s : Arm64.State) :
    (runDecoded loadModulus s).readReg64 .x27 = s.pc + BitVec.ofNat 64 (arm64ModulusOffset - 509*4) ∧
      (runDecoded loadModulus s).mem = s.mem ∧ (runDecoded loadModulus s).sp = s.sp ∧
      (runDecoded loadModulus s).status = s.status ∧
      (runDecoded loadModulus s).readReg64 .x0 = s.readReg64 .x0 ∧
      (runDecoded loadModulus s).readReg64 .lr = s.readReg64 .lr := by
  simp (config := {decide := true}) [loadModulus, runDecoded, Arm64.execInstWithSvc, Arm64.State.writeReg,
    Crypto.ARM64.Imported.trace_read_write_reg64, Arm64.Reg.x27, Arm64.Reg.x0, Arm64.Reg.lr,
    arm64ModulusOffset]

end Crypto.BlsFp2Mul.ARM64
