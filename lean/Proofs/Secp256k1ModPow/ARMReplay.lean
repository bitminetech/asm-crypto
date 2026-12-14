import Proofs.Secp256k1ModPow.ARMLinked

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)

def ProductSite.trace (site : ProductSite) (s : Arm64.State) : List InstructionObservation :=
  decodedEvents (prepare site.rightOffset ++ [site.instruction]) s ++
    decodedEvents Crypto.Ed25519.ScalarMul.ARM64.code (site.callee s)

def productTraces (s : Arm64.State) : List InstructionObservation :=
  let square := savedSquare s
  let branchTrace := decodedEvents (examineBit ++ [skip]) square
  ProductSite.square.trace s ++ decodedEvents saveSquare (ProductSite.square.result s) ++ branchTrace ++
    if branchTaken square then ProductSite.multiply.trace (branch square) else []

def cycleTrace (s : Arm64.State) : List InstructionObservation := productTraces s ++ decodedEvents latch (products s)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
theorem products_replay {base : Word} (s : Arm64.State) (bit : Fin 256) (ready : Ready s)
    (pc : s.pc = base + 96#64) (counter : s.readReg64 .x22 = BitVec.ofNat 64 bit.val)
    (live : s.status = .Running) (wrapped : (imageAt base .exponentiate).CodeLoaded s.mem)
    (multiply : (imageAt base .multiply).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (productTraces s) (products s) := by
  let square := savedSquare s
  have raw : LinkedExecution (imageAt base) s (ProductSite.square.trace s) (ProductSite.square.result s) :=
    ProductSite.square.linked pc wrapped multiply live ready
  have sq : ProductResult .square s square := (square_effect s ready).1
  have sqLive : square.status = .Running := sq.regs.status.trans live
  have sqCounter : square.readReg64 .x22 = BitVec.ofNat 64 bit.val := sq.regs.counter.trans counter
  obtain ⟨_, _, _, innerPC, _, _, _⟩ := ProductSite.square.serial_product s (ProductSite.square.operands s ready)
  have start : (ProductSite.square.result s).pc = base + BitVec.ofNat 64 116 := by
    rw [innerPC, pc, BitVec.add_assoc]
    rfl
  obtain ⟨_, copy⟩ := fragment_replay copy_checked start (raw.keeps_code wrapped) sqLive
  have moved := replay_linked (imageAt := imageAt base) (routine := .exponentiate) copy
    (checkStraightLine_permitted copy_checked)
  rw [copy.decoded_events] at moved
  have squarePath := raw.append moved
  have sqPC : square.pc = base + 140#64 := by
    rw [sq.pc, pc, BitVec.add_assoc]
    rfl
  have gate : Gate square (branch square) bit := branch_effect square bit sq.ready sqCounter
  have gatePath := gate_linked square bit sq.ready sqCounter sqPC sqLive (squarePath.keeps_code wrapped)
  have both := squarePath.append gatePath
  change LinkedExecution (imageAt base) s (ProductSite.square.trace s ++ decodedEvents saveSquare (ProductSite.square.result s) ++ decodedEvents (examineBit ++ [skip]) square ++
    (if branchTaken square then ProductSite.multiply.trace (branch square) else []))
    (if branchTaken square then ProductSite.multiply.result (branch square) else branch square)
  cases bitSet : branchTaken square
  · simpa only [Bool.false_eq_true, if_false, List.append_nil] using both
  · simp only [if_true]
    have taken : (exponentValue square).testBit bit.val = true := gate.tested.symm.trans bitSet
    have nextPC : (branch square).pc = base + BitVec.ofNat 64 ProductSite.multiply.prepareOffset := by
      rw [gate.pc, taken, if_pos rfl, sqPC, BitVec.add_assoc]
      rfl
    have extra := ProductSite.multiply.linked nextPC (both.keeps_code wrapped) (both.keeps_code multiply)
      (gate.regs.status.trans sqLive) gate.ready
    exact both.append extra

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 18000 in
theorem cycle_replay {base : Word} (s : Arm64.State) (bit : Fin 256) (ready : Ready s)
    (pc : s.pc = base + 96#64) (counter : s.readReg64 .x22 = BitVec.ofNat 64 bit.val)
    (live : s.status = .Running) (wrapped : (imageAt base .exponentiate).CodeLoaded s.mem)
    (multiply : (imageAt base .multiply).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (cycleTrace s) (cycle s) := by
  have prod := products_replay s bit ready pc counter live wrapped multiply
  have output := products_effect s bit ready counter
  have after := cycle_effect s bit ready counter
  have latchPC : (products s).pc = base + BitVec.ofNat 64 176 := by
    rw [output.pc, pc, BitVec.add_assoc]
    rfl
  obtain ⟨endEvents, last⟩ := fragment_replay latch_checked latchPC (prod.keeps_code wrapped) (after.status.trans live)
  have path := replay_linked (imageAt := imageAt base) (routine := .exponentiate) last
    (checkStraightLine_permitted latch_checked)
  unfold cycleTrace
  rw [← last.decoded_events]
  exact prod.append path

@[simp] theorem ProductSite.trace_length (site : ProductSite) (s : Arm64.State) : (site.trace s).length = 229 := by
  unfold ProductSite.trace
  simp only [List.length_append, decodedEvents_length, Crypto.Ed25519.ScalarMul.ARM64.checkedCode.1]
  cases site <;> rfl

theorem cycle_length (s : Arm64.State) : (cycleTrace s).length ≤ 470 := by
  unfold cycleTrace productTraces
  simp only [List.length_append, ProductSite.trace_length, decodedEvents_length]
  cases branchTaken (savedSquare s) <;>
    simp only [Bool.false_eq_true, if_false, if_true, List.length_nil, ProductSite.trace_length] <;>
    decide +kernel

end Crypto.Secp256k1.ModPow.ARM64
