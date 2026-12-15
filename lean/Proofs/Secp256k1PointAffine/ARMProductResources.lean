import Proofs.Secp256k1PointAffine.ARMProduct
import Proofs.Secp256k1PointAffine.ARMPowerBounds

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid disjoint_subsets regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block writable_block)
open Crypto.P256.ModMul.ARM64 (inverse)
open Crypto.P256.PointLoad (read_written_limbs kept_limbs kept_word)
open Crypto.Ed25519.ScalarMul.ARM64 (reordered reorder_effect)

set_option maxHeartbeats 6000000
set_option maxRecDepth 17000

def outputOperand : Operand → Prop
  | .outputX | .outputY | .decoded => True
  | _ => False

instance (op : Operand) : Decidable (outputOperand op) := by cases op <;> simp [outputOperand] <;> infer_instance

def slotRegion (s : State) (op : Operand) : Region := ⟨slotAddress s op, 32⟩
def tableRegion (s : State) : Region := ⟨s.readReg64 .x21, 104⟩

def value (s : State) (op : Operand) : Nat := (readLimbs s.mem (slotAddress s op)).value

theorem FrameRegisters.address {s t : State} (h : FrameRegisters s t) (op : Operand) :
    slotAddress t op = slotAddress s op := by
  cases op <;> simp only [slotAddress, h.stack, h.output, h.input]

structure Resources (base : BitVec 64) (s : State) : Prop where
  slotValid : ∀ op, (slotRegion s op).Valid
  slotReads : ∀ op, ReadBlock s.mem (slotAddress s op)
  slotWrites : ∀ op, outputOperand op → WriteBlock s.mem (slotAddress s op)
  tableValid : (tableRegion s).Valid
  tableReadable : ReadBlock s.mem (s.readReg64 .x21)
  inverseReadable : s.mem.canRead (s.readReg64 .x21 + 32#64) 8 = true
  apartTable : ∀ op, outputOperand op → (slotRegion s op).Disjoint (tableRegion s)
  modulus : (readLimbs s.mem (s.readReg64 .x21)).value = prime
  inverse : (s.mem.read64 (s.readReg64 .x21 + 32#64)).toNat = 0xd838091dd2253531
  loaded : ∀ r, (imageAt base r).CodeLoaded s.mem
  live : s.status = .Running

private theorem product_writes_output (i : ProductIndex) : outputOperand (product i).output := by
  exact (by decide +kernel : ∀ j : ProductIndex, outputOperand (product j).output) i

theorem product_resources {base : BitVec 64} (i : ProductIndex) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) (r : Resources base s)
    (reduced : value s (product i).right < prime) :
    Crypto.P256.ModMul.ARM64.Operands (reordered (enteredProduct i s)) := by
  have h := product_entry i s pc
  obtain ⟨dest, lhs, rhs, table, mem, _, _⟩ := reorder_effect (enteredProduct i s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem, lhs, h.memory, h.left]; exact r.slotReads _
  · rw [mem, rhs, h.memory, h.right]; exact r.slotReads _
  · rw [mem, table, h.memory, h.modulus]; exact r.tableReadable
  · rw [mem, table, h.memory, h.modulus]; exact r.inverseReadable
  · rw [inverse, mem, table, h.memory, h.modulus, r.modulus, r.inverse]
    constructor <;> decide +kernel
  · rw [mem, dest, h.memory, h.output]; exact r.slotWrites _ (product_writes_output i)
  · rw [mem, rhs, table, h.memory, h.right, h.modulus, r.modulus]; exact reduced

theorem product_value {base : BitVec 64} {i : ProductIndex} {s t : State} {words : Words}
    (h : ProductResult base i s t words) :
    value t (product i).output = words.value := by
  unfold value
  rw [h.frame.address, h.memory, read_written_limbs]

theorem product_keeps {base : BitVec 64} {i : ProductIndex} {s t : State} {words : Words}
    (h : ProductResult base i s t words) (r : Resources base s) (op : Operand)
    (apart : (slotRegion s (product i).output).Disjoint (slotRegion s op)) :
    value t op = value s op := by
  unfold value
  rw [h.frame.address, h.memory]
  have same := kept_limbs s.mem (slotRegion s (product i).output) (slotRegion s op) words
    rfl (r.slotValid _) (r.slotValid _) apart 0 (by change 0 + 32 ≤ 32; decide)
  exact congrArg Words.value (by simpa [slotRegion] using same)

theorem next_resources {base : BitVec 64} {i : ProductIndex} {s t : State} {words : Words} {events}
    (old : Resources base s) (run : LinkedExecution (imageAt base) s events t)
    (h : ProductResult base i s t words) : Resources base t := by
  have sr (op : Operand) : slotRegion t op = slotRegion s op := by unfold slotRegion; rw [h.frame.address]
  have tr : tableRegion t = tableRegion s := by unfold tableRegion; rw [h.frame.modulus]
  have preserveRead (p : BitVec 64) (allowed : ReadBlock s.mem p) : ReadBlock t.mem p := by
    rw [h.memory]
    exact ⟨writeWords_canRead _ _ _ _ _ _ allowed.first, writeWords_canRead _ _ _ _ _ _ allowed.second,
      writeWords_canRead _ _ _ _ _ _ allowed.third, writeWords_canRead _ _ _ _ _ _ allowed.fourth⟩
  have preserveWrite (p : BitVec 64) (allowed : WriteBlock s.mem p) : WriteBlock t.mem p := by
    rw [h.memory]
    exact ⟨(writeWords_canWrite _ _ _ _ _ _).trans allowed.first,
      (writeWords_canWrite _ _ _ _ _ _).trans allowed.second,
      (writeWords_canWrite _ _ _ _ _ _).trans allowed.third,
      (writeWords_canWrite _ _ _ _ _ _).trans allowed.fourth⟩
  have apart := old.apartTable _ (product_writes_output i)
  refine ⟨fun op => sr op ▸ old.slotValid op, ?_, ?_, tr ▸ old.tableValid, ?_, ?_, ?_, ?_, ?_,
    fun r => run.keeps_code (old.loaded r), h.live⟩
  · intro op
    rw [h.frame.address]
    exact preserveRead _ (old.slotReads op)
  · intro op dest
    rw [h.frame.address]
    exact preserveWrite _ (old.slotWrites op dest)
  · rw [h.frame.modulus]; exact preserveRead _ old.tableReadable
  · rw [h.frame.modulus, h.memory]; exact writeWords_canRead _ _ _ _ _ _ old.inverseReadable
  · intro op dest
    rw [sr, tr]
    exact old.apartTable _ dest
  · rw [h.frame.modulus, h.memory, ← old.modulus]
    have same := kept_limbs s.mem (slotRegion s (product i).output) (tableRegion s) words
      rfl (old.slotValid _) old.tableValid apart 0 (by change 0 + 32 ≤ 104; decide)
    exact congrArg Words.value (by simpa [slotRegion, tableRegion] using same)
  · rw [h.frame.modulus, h.memory, ← old.inverse]
    have same := kept_word s.mem (slotRegion s (product i).output) (tableRegion s) words
      rfl (old.slotValid _) old.tableValid apart 32 (by change 32 + 8 ≤ 104; decide)
    exact congrArg BitVec.toNat same

theorem execute_ready_product {base : BitVec 64} {i : ProductIndex} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) (r : Resources base s)
    (left : value s (product i).left < prime) (right : value s (product i).right < prime) :
    ∃ words, LinkedExecution (imageAt base) s (productEvents i s) (productRun i s) ∧
      ProductResult base i s (productRun i s) words ∧
      Resources base (productRun i s) ∧
      value (productRun i s) (product i).output =
        Crypto.P256.ModMul.referenceValue prime (value s (product i).left) (value s (product i).right) := by
  obtain ⟨words, run, result⟩ := execute_product i s pc r.live (r.loaded _) (r.loaded _)
    (product_resources i s pc r right) (r.modulus.symm ▸ left) (r.modulus.symm ▸ right)
  refine ⟨words, run, result, next_resources r run result, (product_value result).trans ?_⟩
  rw [result.value, r.modulus]
  rfl

end Crypto.Secp256k1.PointAffine.ARM64
