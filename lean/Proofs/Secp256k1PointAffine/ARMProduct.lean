import Proofs.Secp256k1PointAffine.ARMFrame
import Proofs.Secp256k1PointAffine.Arithmetic
import Proofs.Secp256k1ModPow.ARMProducts

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted call_state)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs readLimbs)
open Crypto.P256.ModMul (referenceValue)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open Crypto.Ed25519.ScalarMul.ARM64 (reordered checkedCode)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

def argumentsRun (i : ProductIndex) (s : State) : State := runDecoded (arguments (product i)) s

def enteredProduct (i : ProductIndex) (s : State) : State := runDecoded [jump i] (argumentsRun i s)

def productRun (i : ProductIndex) (s : State) : State := Crypto.Ed25519.ScalarMul.ARM64.execute (enteredProduct i s)

def productEvents (i : ProductIndex) (s : State) : List InstructionObservation :=
  (decodedEvents (arguments (product i)) s ++ [instructionObservation (jump i) (argumentsRun i s)]) ++
    decodedEvents Crypto.Ed25519.ScalarMul.ARM64.code (enteredProduct i s)

private theorem site (i : ProductIndex) :
    argumentOffset i + 16 = callOffset i ∧ callOffset i < 2^64 ∧
      BitVec.ofNat 64 (callOffset i) + BitVec.ofNat 64 (multiplyOffset - callOffset i) =
        BitVec.ofNat 64 multiplyOffset := by
  exact (by decide +kernel : ∀ k : ProductIndex,
    argumentOffset k + 16 = callOffset k ∧ callOffset k < 2^64 ∧
      BitVec.ofNat 64 (callOffset k) + BitVec.ofNat 64 (multiplyOffset - callOffset k) =
        BitVec.ofNat 64 multiplyOffset) i

structure ProductEntry (base : BitVec 64) (i : ProductIndex) (s t : State) : Prop where
  pc : t.pc = multiplyBase base
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (callOffset i + 4)
  output : t.readReg64 .x3 = slotAddress s (product i).output
  left : t.readReg64 .x0 = slotAddress s (product i).left
  right : t.readReg64 .x1 = slotAddress s (product i).right
  modulus : t.readReg64 .x2 = s.readReg64 .x21
  frame : FrameRegisters s t
  memory : t.mem = s.mem
  live : t.status = s.status

theorem product_entry {base : BitVec 64} (i : ProductIndex) (s : State)
    (start : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    ProductEntry base i s (enteredProduct i s) := by
  have args : Prepared (product i) s (argumentsRun i s) := prepare_product i s
  have pc : (argumentsRun i s).pc = base + BitVec.ofNat 64 (callOffset i) := by
    change (argumentsRun i s).pc = _
    rw [args.pc, start, BitVec.add_assoc, ← BitVec.ofNat_add, (site i).1]
  let delta := BitVec.ofNat 64 (multiplyOffset - callOffset i)
  have effect : enteredProduct i s =
      ((argumentsRun i s).writeReg64 .lr ((argumentsRun i s).pc + 4#64)).setPC ((argumentsRun i s).pc + delta) := by
    change Crypto.ChaCha20.ARM64.execute (.bl delta) (argumentsRun i s) = _
    exact call_state _ _
  have kept (reg : BitVec 5) (neq : reg ≠ 30#5) :
      (enteredProduct i s).readReg64 (.gpr reg) = (argumentsRun i s).readReg64 (.gpr reg) := by
    rw [effect]
    simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.Reg.lr,
      Arm64.RegFile.read, Arm64.RegFile.write, neq]
  refine ⟨?_, ?_, (kept 3 (by decide)).trans args.output, (kept 0 (by decide)).trans args.left,
    (kept 1 (by decide)).trans args.right, (kept 2 (by decide)).trans args.modulus,
    ⟨args.frame.stack, (kept 20 (by decide)).trans args.frame.input,
      (kept 19 (by decide)).trans args.frame.output, (kept 21 (by decide)).trans args.frame.modulus,
      (kept 23 (by decide)).trans args.frame.x23,
      (kept 24 (by decide)).trans args.frame.x24,
      (kept 25 (by decide)).trans args.frame.x25,
      (kept 26 (by decide)).trans args.frame.x26,
      (kept 27 (by decide)).trans args.frame.x27,
      (kept 28 (by decide)).trans args.frame.x28⟩,
    args.memory, args.live⟩
  · change (argumentsRun i s).pc + delta = _
    rw [pc, BitVec.add_assoc, (site i).2.2]
    rfl
  · rw [effect]
    simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.Reg.lr,
      Arm64.RegFile.read, Arm64.RegFile.write, pc, BitVec.add_assoc, BitVec.ofNat_add]

structure ProductResult (base : BitVec 64) (i : ProductIndex) (s t : State) (words : Words) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (callOffset i + 4)
  memory : t.mem = writeLimbs s.mem (slotAddress s (product i).output) words
  value : words.value =
    referenceValue (readLimbs s.mem (s.readReg64 .x21)).value
      (readLimbs s.mem (slotAddress s (product i).left)).value
      (readLimbs s.mem (slotAddress s (product i).right)).value
  frame : FrameRegisters s t
  live : t.status = .Running
  success : t.readReg64 .x0 = 0

private theorem residue_bound (m a b : Nat) (positive : 0 < m) :
    Crypto.P256.ModMul.referenceValue m a b < m := by
  unfold Crypto.P256.ModMul.referenceValue
  have h := Int.emod_lt_of_pos ((a : Int) * (b : Int) * Crypto.P256.ModMul.radix.gcdA m)
    (show 0 < (m : Int) by exact_mod_cast positive)
  exact (Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast positive.ne'))).mpr h

theorem execute_product {base : BitVec 64} (i : ProductIndex) (s : State)
    (start : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (live : s.status = .Running) (parent : (imageAt base .wrapper).CodeLoaded s.mem)
    (child : (imageAt base (.leaf .multiply)).CodeLoaded s.mem)
    (grants : Crypto.P256.ModMul.ARM64.Operands (reordered (enteredProduct i s)))
    (left : (readLimbs s.mem (slotAddress s (product i).left)).value <
      (readLimbs s.mem (s.readReg64 .x21)).value)
    (right : (readLimbs s.mem (slotAddress s (product i).right)).value <
      (readLimbs s.mem (s.readReg64 .x21)).value) :
    ∃ words, LinkedExecution (imageAt base) s (productEvents i s) (productRun i s) ∧
      ProductResult base i s (productRun i s) words := by
  have args : Prepared (product i) s (argumentsRun i s) := prepare_product i s
  have aLive := args.live.trans live
  have pc : (argumentsRun i s).pc = base + BitVec.ofNat 64 (callOffset i) := by
    change (argumentsRun i s).pc = _
    rw [args.pc, start, BitVec.add_assoc, ← BitVec.ofNat_add, (site i).1]
  obtain ⟨events, path⟩ := fragment_replay (product_checked i).1 start parent aLive
  have before := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
    (checkStraightLine_permitted (product_checked i).1)
  have parentArgs : (imageAt base .wrapper).CodeLoaded (argumentsRun i s).mem := by
    rw [args.memory]
    exact parent
  have branch := linked_call pc (site i).2.1 aLive parentArgs (product_checked i).2
  have entry := product_entry i s start
  obtain ⟨words, memory, value, pcOut, ready, success⟩ :=
    Crypto.Ed25519.ScalarMul.ARM64.serial (enteredProduct i s) grants
  have active := ready.trans (entry.live.trans live)
  have preserved : RegisterFrame nativeSaved (enteredProduct i s) (productRun i s) := by
    apply decoded_register_frame
    decide +kernel
  have stack : (productRun i s).sp = (enteredProduct i s).sp :=
    Crypto.Kzg.FrMul.ARM64.checkStack (enteredProduct i s) Crypto.Ed25519.ScalarMul.ARM64.code (by decide +kernel)
  have linkedImage : (Crypto.Ed25519.ScalarMul.ARM64.program (multiplyBase base)).CodeLoaded (enteredProduct i s).mem := by
    rw [entry.memory, ← linked_multiplier]
    exact child
  have childPC : (enteredProduct i s).pc = multiplyBase base + BitVec.ofNat 64 0 := by
    simpa using entry.pc
  obtain ⟨calleeEvents, callee⟩ :=
    fragment_replay checkedCode.2 childPC linkedImage active
  have calleeChecked : Crypto.Poly1305.ARM64.Replay
      (Crypto.Ed25519.ScalarMul.ARM64.program (multiplyBase base)) (enteredProduct i s)
      Crypto.Ed25519.ScalarMul.ARM64.code calleeEvents (productRun i s) := callee
  rw [← linked_multiplier] at calleeChecked
  have body := replay_linked (imageAt := imageAt base) (routine := Image.leaf .multiply) calleeChecked
    (checkStraightLine_permitted checkedCode.2)
  have beforeExact : LinkedExecution (imageAt base) s (decodedEvents (arguments (product i)) s) (argumentsRun i s) :=
    path.decoded_events ▸ before
  have bodyExact : LinkedExecution (imageAt base) (enteredProduct i s)
      (decodedEvents Crypto.Ed25519.ScalarMul.ARM64.code (enteredProduct i s)) (productRun i s) :=
    calleeChecked.decoded_events ▸ body
  refine ⟨words, (beforeExact.append branch).append bodyExact, pcOut.trans entry.link, ?_, ?_,
    ⟨stack.trans entry.frame.stack,
      (preserved.regs 20 (by decide)).trans entry.frame.input,
      (preserved.regs 19 (by decide)).trans entry.frame.output,
      (preserved.regs 21 (by decide)).trans entry.frame.modulus,
      (preserved.regs 23 (by decide)).trans entry.frame.x23,
      (preserved.regs 24 (by decide)).trans entry.frame.x24,
      (preserved.regs 25 (by decide)).trans entry.frame.x25,
      (preserved.regs 26 (by decide)).trans entry.frame.x26,
      (preserved.regs 27 (by decide)).trans entry.frame.x27,
      (preserved.regs 28 (by decide)).trans entry.frame.x28⟩, active, success⟩
  · simpa only [entry.memory, entry.output] using memory
  · have decode (w : Words) : ofLE (toLE 32 w.value) = w.value := by
      rw [ofLE_toLE]
      exact Nat.mod_eq_of_lt w.value_lt
    rw [Crypto.P256.ModMul.referenceBytes, decode, decode, decode, entry.memory, entry.left,
      entry.right, entry.modulus] at value
    have decoded := congrArg ofLE value
    rw [decode, ofLE_toLE] at decoded
    have positive : 0 < (readLimbs s.mem (s.readReg64 .x21)).value := Nat.zero_lt_of_lt left
    have bound := (residue_bound _
      (readLimbs s.mem (slotAddress s (product i).left)).value
      (readLimbs s.mem (slotAddress s (product i).right)).value positive).trans
        (readLimbs s.mem (s.readReg64 .x21)).value_lt
    change _ < 256 ^ 32 at bound
    rwa [Nat.mod_eq_of_lt bound] at decoded

end Crypto.Secp256k1.PointAffine.ARM64
