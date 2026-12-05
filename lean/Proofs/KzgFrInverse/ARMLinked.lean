import Proofs.ARM64.LinkedExecution
import Proofs.KzgFrInverse.ARMProducts
import Proofs.KzgFrInverse.ARMLatch

namespace Crypto.Kzg.FrInverse.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64
  (Replay routineImage decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)

inductive Image where
  | inverse | power | product

def inverseImage := routineImage arm64InverseInstructions
def powerImage := routineImage arm64PowerInstructions

def powerBase (base : Word) : Word := base + BitVec.ofInt 64 arm64PowerDelta
def productBase (base : Word) : Word := powerBase base + BitVec.ofInt 64 arm64MultiplyDelta

def imageAt (base : Word) : Image → Arm64.Program
  | .inverse => inverseImage base
  | .power => powerImage (powerBase base)
  | .product => Crypto.Kzg.FrMul.ARM64.program (productBase base)

theorem inverse_entry_fetched : checkStraightLine inverseImage 0 inverseEnter = true := by decide +kernel
theorem inverse_call_fetched : decodeAt inverseImage 0x20 = some enterPower := by decide +kernel
theorem inverse_exit_fetched : checkStraightLine inverseImage 0x24
    (Crypto.HMACSHA256.ARM64.restoreCode 96) = true := by decide +kernel
theorem power_entry_fetched : checkStraightLine powerImage 0 powerEnter = true := by decide +kernel
theorem scan_test_fetched : checkStraightLine powerImage 0x60 (examineBit.take 2) = true := by
  decide +kernel
theorem scan_latch_fetched : checkStraightLine powerImage 0x70 scanLatch = true := by decide +kernel
theorem round_test_fetched : checkStraightLine powerImage 0x8c (examineBit.take 2) = true := by
  decide +kernel
theorem round_latch_fetched : checkStraightLine powerImage 0xac roundLatch = true := by decide +kernel
theorem power_exit_fetched : checkStraightLine powerImage 0xb4 powerReturn = true := by decide +kernel

theorem ProductSite.prepare_fetched (site : ProductSite) :
    checkStraightLine powerImage site.prepareOffset (prepareOperands site.rightOffset) = true := by
  cases site <;> decide +kernel

theorem ProductSite.call_fetched (site : ProductSite) :
    decodeAt powerImage (site.prepareOffset + 12) = some site.instruction := by
  cases site <;> decide +kernel

theorem declared_instruction (bytes : List (Array UInt8)) (base pc : Word) (offset : Nat) (op : Arm64.Instr)
    (relative : (pc - base).toNat = offset) (decoded : decodeAt (routineImage bytes) offset = some op) :
    (routineImage bytes base).fetch pc = some op := by
  change (((routineImage bytes base).readWordOff (pc - base).toNat).bind Arm64.decode) = _
  rw [relative]
  exact decoded

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem ProductSite.linked_product_events (site : ProductSite) {base : Word} {s : Arm64.State}
    (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (powerLoaded : (imageAt base .power).CodeLoaded s.mem)
    (productLoaded : (imageAt base .product).CodeLoaded s.mem)
    (running : s.status = .Running) (operands : Crypto.Kzg.FrMul.ARM64.Operands (site.callee s)) :
    ∃ prep body, Replay (imageAt base .power) s (prepareOperands site.rightOffset) prep (site.prepare s) ∧
      Replay (imageAt base .product) (site.callee s) Crypto.Kzg.FrMul.ARM64.code body (site.result s) ∧
      LinkedExecution (imageAt base) s (prep ++ [instructionObservation site.instruction (site.prepare s)] ++ body)
        (site.result s) := by
  let prepared := site.prepare s
  have prep := site.prepare_effect s
  have active : prepared.status = .Running := prep.2.2.2.2.2.2.trans running
  obtain ⟨before, ready⟩ := fragment_replay site.prepare_fetched pc powerLoaded active
  have prepareAllowed := checkStraightLine_permitted site.prepare_fetched
  have powerAtCall := ready.keeps_code prepareAllowed powerLoaded
  have declared : (imageAt base .power).fetch prepared.pc = some site.instruction := by
    have off : (prepared.pc - powerBase base).toNat = site.prepareOffset + 12 := by
      change ((site.prepare s).pc - powerBase base).toNat = _
      rw [prep.2.2.2.1, pc, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta]
      cases site <;> rfl
    exact declared_instruction arm64PowerInstructions (powerBase base) prepared.pc
      (site.prepareOffset + 12) site.instruction off site.call_fetched
  have entered := site.enter s (powerBase base) pc
  have jump : LinkedExecution (imageAt base) prepared [instructionObservation site.instruction prepared]
      (site.callee s) := by
    have allow : Crypto.ARM64.Linked.Operation site.instruction := by cases site <;> exact .call _
    have fetched : (imageAt base .power).fetchMem prepared.mem prepared.pc = some site.instruction :=
      loaded_fetch_of_fetch (prog := imageAt base .power) powerAtCall declared
    have calleeRunning : (site.callee s).status = .Running := entered.2.2.2.2.2.2.2.trans running
    change LinkedExecution (imageAt base) prepared [instructionObservation site.instruction prepared]
      (execute site.instruction prepared)
    exact LinkedExecution.step (imageAt := imageAt base) (routine := Image.power) allow active declared fetched
      (.nil _ calleeRunning)
  have loaded : (imageAt base .product).CodeLoaded (site.callee s).mem := by
    rw [entered.2.2.2.2.2.1]
    exact productLoaded
  have bodyPC : (site.callee s).pc = productBase base + BitVec.ofNat 64 0 := by
    rw [entered.1, productBase]
    simp
  obtain ⟨_, _, _, _, done, _, _⟩ := site.serial_product s (powerBase base) pc operands
  obtain ⟨body, replay⟩ := fragment_replay Crypto.Kzg.FrMul.ARM64.verified_code.2 bodyPC loaded (done.trans running)
  have left := replay_linked (imageAt := imageAt base) (routine := Image.power) ready prepareAllowed
  have middle := replay_linked (imageAt := imageAt base) (routine := Image.product) replay
    (checkStraightLine_permitted Crypto.Kzg.FrMul.ARM64.verified_code.2)
  exact ⟨before, body, ready, replay, (left.append jump).append middle⟩

theorem ProductSite.linked_product (site : ProductSite) {base : Word} {s : Arm64.State}
    (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (powerLoaded : (imageAt base .power).CodeLoaded s.mem)
    (productLoaded : (imageAt base .product).CodeLoaded s.mem)
    (running : s.status = .Running) (operands : Crypto.Kzg.FrMul.ARM64.Operands (site.callee s)) :
    ∃ events, LinkedExecution (imageAt base) s events (site.result s) := by
  obtain ⟨_, _, _, _, path⟩ := site.linked_product_events pc powerLoaded productLoaded running operands
  exact ⟨_, path⟩

end Crypto.Kzg.FrInverse.ARM64
