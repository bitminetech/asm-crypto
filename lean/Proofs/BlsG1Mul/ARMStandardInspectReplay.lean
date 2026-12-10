import Proofs.BlsG1Mul.ARMStandardReplay
import Proofs.BlsG1Mul.ARMSetup

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ARM64.Linked (PureOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

private def probeCode : List Instr := examineBit.take 2
private def variableShift : Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x21

private theorem probe_checked : checkStraightLine program 236 probeCode = true ∧
    decodeAt program 244 = some variableShift := by decide +kernel
private theorem setup_checked : checkStraightLine program 248 setupCode = true := by decide +kernel

theorem inspect_replay {base : BitVec 64} {s : State} (bit : Fin 256)
    (pc : s.pc = base + 236#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 bit.val)
    (read : s.mem.canRead (scalarAddr s bit) 8 = true) :
    LinkedExecution base s (decodedEvents examineBit s) (runDecoded examineBit s) := by
  let t := runDecoded probeCode s
  have effect := inspect_effect s bit counter read
  have sameStatus : (runDecoded examineBit s).status = t.status := rfl
  have good : t.status = .Running := sameStatus.symm.trans (effect.status.trans live)
  have first := fragment probe_checked.1 pc loaded good
  have next : t.pc = base + BitVec.ofNat 64 244 := by
    have nextFinal : t.pc + 4#64 = s.pc + 12#64 := effect.pc
    rw [pc, BitVec.add_assoc] at nextFinal
    change t.pc + 4#64 = base + 248#64 at nextFinal
    change t.pc = base + 244#64
    bv_omega
  have shift := site probe_checked.2 next (by decide) (first.keeps_code loaded)
    (.pure (PureOperation.variableShiftRight64 .x10 .x10 .x21)) good (effect.status.trans live)
  have events : decodedEvents examineBit s = decodedEvents probeCode s ++ [instructionObservation variableShift t] := rfl
  rw [events]
  exact first.append shift

theorem setup_replay {base : BitVec 64} {s : State}
    (pc : s.pc = base + 248#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution base s (decodedEvents setupCode s) (runDecoded setupCode s) := by
  exact fragment setup_checked pc loaded ((setup_effect s).status.trans live)

#print axioms inspect_replay
#print axioms setup_replay
end Crypto.BlsG1Mul.ARM64.Standard
