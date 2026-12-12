import Proofs.KzgFrPow.ARMProduct
import Proofs.ARM64.LinkedExecution

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Crypto.Kzg.FrPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay decodeAt routineImage checkStraightLine_permitted fragment_replay)

theorem declared_instruction (bytes : List (Array UInt8)) (base pc : Word) (offset : Nat)
    (op : Arm64.Instr) (relative : (pc - base).toNat = offset)
    (decoded : decodeAt (routineImage bytes) offset = some op) :
    (routineImage bytes base).fetch pc = some op := by
  change (((routineImage bytes base).readWordOff (pc - base).toNat).bind Arm64.decode) = _
  rw [relative]
  exact decoded

set_option maxHeartbeats 5000000 in
theorem Product.linked_product_events (site : Product) {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (powerLoaded : (imageAt base .power).CodeLoaded s.mem)
    (productLoaded : (imageAt base .product).CodeLoaded s.mem)
    (running : s.status = .Running) (operands : Crypto.Kzg.FrMul.ARM64.Operands (site.callee s)) :
    ∃ prep body, Replay (imageAt base .power) s site.prepare prep (site.prepared s) ∧
      Replay (imageAt base .product) (site.callee s) Crypto.Kzg.FrMul.ARM64.code body (site.result s) ∧
      LinkedExecution (imageAt base) s (prep ++ [instructionObservation site.call (site.prepared s)] ++ body)
        (site.result s) := by
  let prepared := site.prepared s
  have prep := site.prepare_effect s
  have active : prepared.status = .Running := prep.2.2.2.2.2.2.trans running
  obtain ⟨before, ready⟩ := fragment_replay site.preparation_fetched pc powerLoaded active
  have prepareAllowed := checkStraightLine_permitted site.preparation_fetched
  have powerAtCall := ready.keeps_code prepareAllowed powerLoaded
  have declared : (imageAt base .power).fetch prepared.pc = some site.call := by
    have off : (prepared.pc - base).toNat = site.prepareOffset + 12 := by
      change ((site.prepared s).pc - base).toNat = _
      rw [prep.2.2.2.1, pc, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta]
      cases site <;> rfl
    exact declared_instruction arm64Instructions base prepared.pc
      (site.prepareOffset + 12) site.call off site.call_fetched
  have entered := site.enter s base pc
  have jump : LinkedExecution (imageAt base) prepared [instructionObservation site.call prepared]
      (site.callee s) := by
    have allow : Crypto.ARM64.Linked.Operation site.call := by cases site <;> exact .call _
    have fetched : (imageAt base .power).fetchMem prepared.mem prepared.pc = some site.call :=
      loaded_fetch_of_fetch (prog := imageAt base .power) powerAtCall declared
    have calleeRunning : (site.callee s).status = .Running := entered.2.2.2.2.2.2.2.trans running
    change LinkedExecution (imageAt base) prepared [instructionObservation site.call prepared]
      (execute site.call prepared)
    exact LinkedExecution.step (imageAt := imageAt base) (routine := Image.power) allow active declared fetched
      (.nil _ calleeRunning)
  have loaded : (imageAt base .product).CodeLoaded (site.callee s).mem := by
    rw [entered.2.2.2.2.2.1]
    exact productLoaded
  have bodyPC : (site.callee s).pc = productBase base + BitVec.ofNat 64 0 := by
    rw [entered.1, productBase]
    simp
  obtain ⟨_, _, _, _, done, _, _, _⟩ := site.serial_product s base pc operands
  obtain ⟨body, replay⟩ := fragment_replay Crypto.Kzg.FrMul.ARM64.verified_code.2 bodyPC loaded (done.trans running)
  have left := replay_linked (imageAt := imageAt base) (routine := Image.power) ready prepareAllowed
  have middle := replay_linked (imageAt := imageAt base) (routine := Image.product) replay
    (checkStraightLine_permitted Crypto.Kzg.FrMul.ARM64.verified_code.2)
  exact ⟨before, body, ready, replay, (left.append jump).append middle⟩

end Crypto.Kzg.FrPow.ARM64
