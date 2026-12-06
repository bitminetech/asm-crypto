import Proofs.BlsFp2Inverse.ARMLinked

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64
  (Replay routineImage decodeAt checkStraightLine checkStraightLine_permitted fragment_replay call_state)

def wrapperImage := routineImage arm64Instructions

abbrev Checked (off : Nat) (ops : List Instr) := checkStraightLine wrapperImage off ops = true

def setupOffset (site : Site) : Nat := site.armOffset - (arguments site).length * 4

theorem enter_checked : Checked 0 enter := by decide +kernel
theorem leave_checked : Checked 128 leave := by decide +kernel
theorem args_checked (site : Site) : Checked (setupOffset site) (arguments site) := by
  cases site <;> decide +kernel

theorem wrapper_fragment {base : LinkedAddress} {s : State} {off : Nat} {ops : List Instr}
    (checked : Checked off ops) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : (runDecoded ops s).status = .Running) :
    ∃ trace, Replay (imageAt base .wrapper) s ops trace (runDecoded ops s) ∧
      LinkedExecution (imageAt base) s trace (runDecoded ops s) := by
  obtain ⟨trace, replay⟩ := fragment_replay checked pc loaded live
  exact ⟨trace, replay, replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted checked)⟩

theorem arm_call {base : LinkedAddress} {s : State} (site : Site)
    (pc : s.pc = base + BitVec.ofNat 64 site.armOffset)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation (call site) s] (execute (call site) s) := by
  have decoded : decodeAt wrapperImage site.armOffset = some (call site) := by
    cases site <;> decide +kernel
  have relative : (s.pc - base).toNat = site.armOffset := by
    have fits : site.armOffset < 2 ^ 64 := by cases site <;> decide
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (imageAt base .wrapper).fetch s.pc = some (call site) := by
    change ((wrapperImage base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [relative]
    exact decoded
  have after : (execute (call site) s).status = .Running := by
    rw [call, call_state]
    exact live
  exact .step (routine := Image.wrapper) (.call _) live declared
    (loaded_fetch_of_fetch loaded declared) (.nil _ after)

theorem argument_pc {base : LinkedAddress} {s : State} (site : Site)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset site)) :
    (runDecoded (arguments site) s).pc = base + BitVec.ofNat 64 site.armOffset := by
  cases site <;>
    simp (config := {decide := true}) [arguments, Site.arguments, setupOffset, Site.armOffset, baseRegister,
      byteOffset, runDecoded, Crypto.Poly1305.ARM64.addImm, execInstWithSvc, execAddSubImm, evalAddSub,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, pc, BitVec.add_assoc]

theorem callee_pc {base : LinkedAddress} {s : State} (site : Site)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset site)) :
    (entered site s).pc = operationAt site.operation base ∧
      (entered site s).readReg64 .lr = base + BitVec.ofNat 64 (site.armOffset + 4) := by
  have address := argument_pc site pc
  rw [entered, call, call_state]
  constructor
  · change (runDecoded (arguments site) s).pc + _ = _
    rw [address, operationAt, BitVec.add_assoc]
    cases site <;> rfl
  · change ((runDecoded (arguments site) s).writeReg64 .lr
        ((runDecoded (arguments site) s).pc + 4#64)).readReg64 .lr = _
    simp [State.readReg64, State.writeReg64, Reg.lr, RegFile.read, RegFile.write,
      address, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsFp2Inverse.ARM64
