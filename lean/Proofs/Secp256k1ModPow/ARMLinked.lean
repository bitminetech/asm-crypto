import Proofs.Secp256k1ModPow.ARMExit
import Proofs.ARM64.LinkedExecution
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay routineImage decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)

inductive Image where
  | exponentiate | multiply

def exponentImage := routineImage instructions

def multiplyBase (base : Word) : Word := base + BitVec.ofNat 64 multiplierOffset

def imageAt (base : Word) : Image → Arm64.Program
  | .exponentiate => exponentImage base
  | .multiply => Crypto.Ed25519.ScalarMul.ARM64.program (multiplyBase base)

theorem entry_checked : checkStraightLine exponentImage 0 enter = true := by decide +kernel

theorem exit_checked : checkStraightLine exponentImage 184 leave = true := by decide +kernel

theorem latch_checked : checkStraightLine exponentImage 176 latch = true := by decide +kernel

theorem copy_checked : checkStraightLine exponentImage 116 saveSquare = true := by decide +kernel

theorem exponent_load_checked : checkStraightLine exponentImage 140 (examineBit.take 2) = true := by decide +kernel

theorem ProductSite.prepare_checked (site : ProductSite) :
    checkStraightLine exponentImage site.prepareOffset (prepare site.rightOffset) = true := by
  cases site <;> decide +kernel

theorem ProductSite.call_checked (site : ProductSite) :
    decodeAt exponentImage (site.prepareOffset + 16) = some site.instruction := by
  cases site <;> decide +kernel

private theorem declared {base : Word} {s : Arm64.State} {off : Nat} {op : Arm64.Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (opcode : decodeAt exponentImage off = some op) : (exponentImage base).fetch s.pc = some op := by
  have index : (s.pc - base).toNat = off := by rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((exponentImage base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [index]
  exact opcode

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
private theorem step_at {base : Word} {s : Arm64.State} {off : Nat} {op : Arm64.Instr}
    (allowed : Operation op) (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (opcode : decodeAt exponentImage off = some op) (loaded : (exponentImage base).CodeLoaded s.mem)
    (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have site := declared pc fits opcode
  have fetch := loaded_fetch_of_fetch loaded site
  exact LinkedExecution.step (imageAt := imageAt base) (routine := .exponentiate) allowed live site fetch (.nil _ next)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32768 in
theorem ProductSite.linked (site : ProductSite) {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (loaded : (exponentImage base).CodeLoaded s.mem)
    (multiplier : (imageAt base .multiply).CodeLoaded s.mem)
    (live : s.status = .Running) (initial : Ready s) :
    LinkedExecution (imageAt base) s
      (decodedEvents (prepare site.rightOffset ++ [site.instruction]) s ++
        decodedEvents Crypto.Ed25519.ScalarMul.ARM64.code (site.callee s)) (site.result s) := by
  let before := site.prepared s
  have setup := site.prepare_effect s
  have setupLive : before.status = .Running := setup.status.trans live
  obtain ⟨preEvents, prep⟩ := fragment_replay site.prepare_checked pc loaded setupLive
  have legal := checkStraightLine_permitted site.prepare_checked
  have remaining := prep.keeps_code legal loaded
  have callPC : before.pc = base + BitVec.ofNat 64 (site.prepareOffset + 16) := by
    rw [show before.pc = _ from setup.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have jumpAllowed : Operation site.instruction := .call _
  obtain ⟨_, _, _, _, _, calleeMem, _, calleeLive⟩ := site.enter s
  have call := step_at jumpAllowed callPC (by cases site <;> decide) site.call_checked remaining setupLive (calleeLive.trans live)
  have productLoaded : (imageAt base .multiply).CodeLoaded (site.callee s).mem := by
    rw [calleeMem]
    exact multiplier
  have productPC : (site.callee s).pc = multiplyBase base + BitVec.ofNat 64 0 := by
    rw [site.target s base pc, multiplyBase, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨_, _, _, _, status, _, _⟩ := site.serial_product s (site.operands s initial)
  have resultLive := status.trans live
  obtain ⟨body, product⟩ := fragment_replay Crypto.Ed25519.ScalarMul.ARM64.checkedCode.2 productPC productLoaded resultLive
  have beforeCall := replay_linked (imageAt := imageAt base) (routine := .exponentiate) prep legal
  have child := replay_linked (imageAt := imageAt base) (routine := .multiply) product
    (checkStraightLine_permitted Crypto.Ed25519.ScalarMul.ARM64.checkedCode.2)
  have observed : decodedEvents (prepare site.rightOffset ++ [site.instruction]) s =
      preEvents ++ [instructionObservation site.instruction before] := by
    rw [prep.decoded_events]
    cases site <;> rfl
  rw [observed, ← product.decoded_events]
  exact (beforeCall.append call).append child

private def exponentShift : Arm64.Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x22

private theorem shift_checked : decodeAt exponentImage 148 = some exponentShift := by decide +kernel

private theorem branch_checked : decodeAt exponentImage 152 = some skip := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem gate_linked {base : Word} (s : Arm64.State) (bit : Fin 256) (ready : Ready s)
    (counter : s.readReg64 .x22 = BitVec.ofNat 64 bit.val) (pc : s.pc = base + 140#64)
    (live : s.status = .Running) (loaded : (exponentImage base).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (decodedEvents (examineBit ++ [skip]) s) (branch s) := by
  let read := runDecoded (examineBit.take 2) s
  let checked := runDecoded examineBit s
  have shiftRun : execute exponentShift read = checked := rfl
  have inspected : Inspected s checked bit := inspect_effect s bit counter (exponent_read s bit ready.expReads)
  have e : Gate s (branch s) bit := branch_effect s bit ready counter
  have readyLive : checked.status = .Running := inspected.status.trans live
  have shiftLive : (execute exponentShift read).status = .Running := by rw [shiftRun]; exact readyLive
  have readLive : read.status = .Running := shiftLive
  have pcFirst : s.pc = base + BitVec.ofNat 64 140 := pc
  obtain ⟨front, started⟩ := fragment_replay exponent_load_checked pcFirst loaded readLive
  have allowed := checkStraightLine_permitted exponent_load_checked
  have stillLoaded := started.keeps_code allowed loaded
  have shiftPC : read.pc = base + BitVec.ofNat 64 148 := by
    have advance : (execute exponentShift read).pc = read.pc + 4#64 := rfl
    rw [shiftRun, inspected.pc, pc, BitVec.add_assoc] at advance
    have same : read.pc + 4#64 = (base + BitVec.ofNat 64 148) + 4#64 := by
      rw [advance.symm, BitVec.add_assoc]
      rfl
    exact (BitVec.add_right_inj 4#64).mp (by simpa only [BitVec.add_comm 4#64] using same)
  have sh := step_at (.pure (PureOperation.variableShiftRight64 .x10 .x10 .x22)) shiftPC
    (by decide) shift_checked stillLoaded readLive shiftLive
  change LinkedExecution (imageAt base) read [instructionObservation exponentShift read] (execute exponentShift read) at sh
  rw [shiftRun] at sh
  have beforeBranch : (exponentImage base).CodeLoaded checked.mem := by
    rw [inspected.memory]
    exact loaded
  have branchPC : checked.pc = base + BitVec.ofNat 64 152 := by
    rw [inspected.pc, pc, BitVec.add_assoc]
    rfl
  have branchLive : (execute skip checked).status = .Running := e.regs.status.trans live
  have jump := step_at (.pure (PureOperation.testBit .W32 false .x10 0 24#64)) branchPC (by decide)
    branch_checked beforeBranch readyLive branchLive
  have head := replay_linked (imageAt := imageAt base) (routine := .exponentiate) started allowed
  have trace : decodedEvents (examineBit ++ [skip]) s =
      (front ++ [instructionObservation exponentShift read]) ++ [instructionObservation skip checked] := by
    rw [started.decoded_events]
    rfl
  rw [trace]
  exact (head.append sh).append jump

end Crypto.Secp256k1.ModPow.ARM64
