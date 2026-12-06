import Proofs.Ed25519FePow.RISCV64Code
import Proofs.Ed25519FePow.RISCV64Math
import Proofs.Ed25519PublicKey.RISCV64PowerSavedFrame

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64
  (PowerOutputAccess accumulator_memory fieldAt powerAccumulator powerLoop powerOutputCode
    powerOutput_value powerReturnCode powerSetAccumulator snapshotBase snapshotCode snapshot_effect_bounded
    snapshotWord writePowerOutput)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open EthLib.Base.ByteOrder (ofLE)

private def powerArguments : List Op := [scalar (.add 8 0 12) 2, scalar (.add 18 0 11) 2]

def powerSaved (s : CPU) := execute (callerEnter 64) s
def powerSnapshotStart (s : CPU) := execute powerArguments (powerSaved s)
def powerEntered (s : CPU) := execute powerSetup s
def powerComputed (s : CPU) := powerLoop (powerEntered s) 255
def powerCopied (s : CPU) := execute (powerOutputCode ++ [successStatus]) s
def powerReturned (s : CPU) := execute powerReturnCode (powerCopied s)

theorem setup_shape (s : CPU) :
    powerEntered s = execute powerSetAccumulator (execute (snapshotCode 10#5 0 4) (powerSnapshotStart s)) := by
  have code : powerSetup = callerEnter 64 ++ powerArguments ++ snapshotCode 10#5 0 4 ++ powerSetAccumulator :=
    rfl
  simp only [powerEntered, code, execute_append, powerSnapshotStart, powerSaved]

theorem setup_initial (s : CPU) : ofLE (powerAccumulator (powerEntered s)) = 1 := by
  rw [setup_shape]
  let input := execute (snapshotCode 10#5 0 4) (powerSnapshotStart s)
  let start := input.reg 2#5 + 32#64
  have stack : (execute powerSetAccumulator input).reg 2#5 = input.reg 2#5 :=
    execute_keeps_register _ _ _ (by decide +kernel)
  have words := accumulator_memory input
  have mem : (execute powerSetAccumulator input).mem =
      writeWords input.mem start (fun i => if i = 0 then 1#64 else 0#64) 4 := by
    rw [words]
    simp only [writeWords, start, BitVec.add_assoc]
    rfl
  have word (i : Fin 4) :
      (execute powerSetAccumulator input).mem.read64 (start + BitVec.ofNat 64 (8 * i.val)) =
        (if i.val = 0 then 1#64 else 0#64) := by
    rw [mem]
    exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)
  let m := (execute powerSetAccumulator input).mem
  have a : m.read64 start = 1#64 := by simpa using word 0
  have b : m.read64 (start + 8) = 0#64 := word 1
  have c : m.read64 (start + 16) = 0#64 := word 2
  have d : m.read64 (start + 24) = 0#64 := word 3
  change ofLE (powerAccumulator (execute powerSetAccumulator input)) = 1
  unfold powerAccumulator fieldAt memoryWords
  rw [stack]
  change ofLE (⟨m.read64 start, m.read64 (start + 8), m.read64 (start + 16), m.read64 (start + 24)⟩ : Words).bytes = 1
  rw [a, b, c, d]
  decide +kernel

private theorem successCode (s : CPU) :
    let out := execute [successStatus] s
    out.mem = s.mem ∧ out.reg 10#5 = 0#64 := by
  simp (config := {decide := true}) [execute, successStatus, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.advance, CPU.put]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem return_value (s : CPU) (access : PowerOutputAccess s) :
    fieldAt (powerReturned s) (s.reg 8#5) = powerAccumulator s ∧ (powerReturned s).reg 10#5 = 0#64 := by
  let copied := writePowerOutput s 4
  have shape : powerCopied s = execute [successStatus] copied := by
    simp only [powerCopied, execute_append]
    rfl
  have visible := successCode copied
  have mem : (powerReturned s).mem = (powerCopied s).mem := by
    unfold powerReturned powerReturnCode
    rw [caller_leave_execution]
    change (reloadedFrame 64 (powerCopied s)).mem = (powerCopied s).mem
    exact reloaded_memory _ _
  have result := powerOutput_value s access
  constructor
  · simpa only [fieldAt, memoryWords, mem, shape, visible.1] using result
  · unfold powerReturned
    rw [execute_keeps_register _ _ _ (by decide +kernel), shape]
    exact visible.2

end Crypto.Ed25519.FePow.RISCV64
