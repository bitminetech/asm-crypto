import Proofs.Ed25519ScalarMul.ARM64Ambient
import Proofs.Secp256k1ModPow.ARMCode
import Proofs.P256ModPow.Exponent
import Proofs.Poly1305.ARM64Linked

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.P256.ModMul.ARM64 (Operands serial_effect)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open Crypto.P256.ModAdd (Words)
open Crypto.X25519.Mul.ARM64 (mov)

inductive ProductSite where
  | square
  | multiply

def ProductSite.prepareOffset : ProductSite → Nat
  | .square => 96
  | .multiply => 156

def ProductSite.rightOffset : ProductSite → BitVec 12
  | .square => 32
  | .multiply => 0

def ProductSite.displacement (site : ProductSite) : BitVec 64 :=
  BitVec.ofNat 64 (multiplierOffset - (site.prepareOffset + 16))

def ProductSite.instruction (site : ProductSite) : Arm64.Instr := .bl site.displacement

@[simp] theorem ProductSite.square_instruction : ProductSite.square.instruction = Crypto.Secp256k1.ModPow.ARM64.square := rfl
@[simp] theorem ProductSite.multiply_instruction : ProductSite.multiply.instruction = Crypto.Secp256k1.ModPow.ARM64.multiply := rfl

def ProductSite.prepared (site : ProductSite) (s : Arm64.State) : Arm64.State :=
  runDecoded (prepare site.rightOffset) s

def ProductSite.callee (site : ProductSite) (s : Arm64.State) : Arm64.State :=
  execute site.instruction (site.prepared s)

def ProductSite.dstOffset : ProductSite → BitVec 64
  | .square => 64
  | .multiply => 32

def ProductSite.leftOffset : ProductSite → BitVec 64
  | .square => 32
  | .multiply => 64

structure Prepared (site : ProductSite) (s t : Arm64.State) : Prop where
  dst : t.readReg64 .x3 = s.sp + site.dstOffset
  left : t.readReg64 .x0 = s.sp + site.leftOffset
  right : t.readReg64 .x1 = s.sp + site.rightOffset.zeroExtend 64
  table : t.readReg64 .x2 = s.readReg64 .x21
  pc : t.pc = s.pc + 16#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status

theorem ProductSite.prepare_effect (site : ProductSite) (s : Arm64.State) :
    Prepared site s (site.prepared s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [ProductSite.prepared, ProductSite.rightOffset, ProductSite.leftOffset, ProductSite.dstOffset, prepare, address, mov,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal,
      Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x21,
      Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem ProductSite.target (site : ProductSite) (s : Arm64.State) (base : BitVec 64)
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset) :
    (site.callee s).pc = base + BitVec.ofNat 64 multiplierOffset := by
  unfold ProductSite.callee ProductSite.instruction
  rw [call_state]
  change (site.prepared s).pc + site.displacement = _
  rw [(site.prepare_effect s).pc, pc, BitVec.add_assoc, BitVec.add_assoc]
  have delta : BitVec.ofNat 64 site.prepareOffset + (16#64 + site.displacement) =
      BitVec.ofNat 64 multiplierOffset := by cases site <;> decide +kernel
  rw [delta]

set_option maxHeartbeats 2500000 in
theorem ProductSite.enter (site : ProductSite) (s : Arm64.State) :
    (site.callee s).readReg64 .lr = s.pc + 20#64 ∧
      (site.callee s).readReg64 .x3 = s.sp + site.dstOffset ∧ (site.callee s).readReg64 .x0 = s.sp + site.leftOffset ∧
      (site.callee s).readReg64 .x1 = s.sp + site.rightOffset.zeroExtend 64 ∧
      (site.callee s).readReg64 .x2 = s.readReg64 .x21 ∧
      (site.callee s).mem = s.mem ∧ (site.callee s).sp = s.sp ∧ (site.callee s).status = s.status := by
  have e := site.prepare_effect s
  have link (d : BitVec 64) : (execute (.bl d) (site.prepared s)).readReg64 .lr = s.pc + 20#64 := by
    rw [call_state, reg_set_pc, show ((site.prepared s).writeReg64 .lr _).readReg64 .lr =
      (site.prepared s).pc + 4#64 from rfl, e.pc, BitVec.add_assoc]
    rfl
  refine ⟨link site.displacement, ?_, ?_, ?_, ?_, e.memory, e.stack, e.status⟩ <;>
    simp only [ProductSite.callee, ProductSite.instruction, call_state, reg_set_pc,
      reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3]
  · exact e.dst
  · exact e.left
  · exact e.right
  · exact e.table

theorem ProductSite.keeps_saved (site : ProductSite) (s : Arm64.State)
    (r : Fin 4) :
    ((site.callee s).readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val)))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) := by
  let index := BitVec.ofNat 5 (19 + r.val)
  have saved : nativeSaved index.toNat = true := by
    have h : ∀ n : Fin 4, nativeSaved (BitVec.ofNat 5 (19 + n.val)).toNat = true := by decide +kernel
    exact h r
  have frame : RegisterFrame nativeSaved s (site.prepared s) := by
    apply decoded_register_frame
    cases site <;> decide +kernel
  have keeps (d : BitVec 64) : (execute (.bl d) (site.prepared s)).readReg64 (.gpr index) =
      (site.prepared s).readReg64 (.gpr index) := by
    have ne : index ≠ 30#5 := by
      have h : ∀ n : Fin 4, BitVec.ofNat 5 (19 + n.val) ≠ 30#5 := by decide +kernel
      exact h r
    rw [call_state, reg_set_pc, Arm64.Reg.lr, reg_write_gpr]
    by_cases zero : index = 31#5 <;> simp [ne, zero, Arm64.State.readReg64, Arm64.RegFile.read]
  exact (keeps site.displacement).trans (frame.regs index saved)

def ProductSite.result (site : ProductSite) (s : Arm64.State) : Arm64.State :=
  runDecoded Crypto.Ed25519.ScalarMul.ARM64.code (site.callee s)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem ProductSite.product_frame (site : ProductSite) (s : Arm64.State) :
    RegisterFrame nativeSaved (site.callee s) (site.result s) := by
  apply decoded_register_frame
  decide +kernel

private theorem residue_bound (m a b : Nat) (positive : 0 < m) :
    Crypto.P256.ModMul.referenceValue m a b < m := by
  unfold Crypto.P256.ModMul.referenceValue
  have h := Int.emod_lt_of_pos ((a : Int) * (b : Int) * Crypto.P256.ModMul.radix.gcdA m)
    (show 0 < (m : Int) by exact_mod_cast positive)
  exact (Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast positive.ne'))).mpr h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem ProductSite.serial_product (site : ProductSite) (s : Arm64.State) (can : Operands (Crypto.Ed25519.ScalarMul.ARM64.reordered (site.callee s))) :
    ∃ words : Words, (site.result s).mem = writeLimbs s.mem (s.sp + site.dstOffset) words ∧
      words.value = Crypto.P256.ModMul.referenceValue (readLimbs s.mem (s.readReg64 .x21)).value
        (readLimbs s.mem (s.sp + site.leftOffset)).value (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value ∧
      (site.result s).pc = s.pc + 20#64 ∧ (site.result s).status = s.status ∧ (site.result s).sp = s.sp ∧
      ∀ r : Fin 4, (site.result s).readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) =
        s.readReg64 (.gpr (BitVec.ofNat 5 (19 + r.val))) := by
  rcases site.enter s with ⟨link, dst, left, right, table, mem, sp, status⟩
  obtain ⟨words, wrote, value, ret, live, _⟩ := Crypto.Ed25519.ScalarMul.ARM64.serial _ can
  have decode (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [ofLE_toLE]
    exact Nat.mod_eq_of_lt w.value_lt
  have positive := can.inverseValid.positive
  obtain ⟨_, _, _, m, memory, _⟩ := Crypto.Ed25519.ScalarMul.ARM64.reorder_effect (site.callee s)
  rw [memory, m, mem, table] at positive
  have bound := (residue_bound _ (readLimbs s.mem (s.sp + site.leftOffset)).value
    (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value positive).trans
      (readLimbs s.mem (s.readReg64 .x21)).value_lt
  have unchanged : (site.result s).sp = (site.callee s).sp := by
    exact Crypto.Kzg.FrMul.ARM64.checkStack (site.callee s) Crypto.Ed25519.ScalarMul.ARM64.code (by decide +kernel)
  refine ⟨words, ?_, ?_, ret.trans link, live.trans status, unchanged.trans sp, ?_⟩
  · simpa only [mem, dst] using wrote
  · rw [Crypto.P256.ModMul.referenceBytes, decode, decode, decode, mem, left, right, table] at value
    have decoded := congrArg ofLE value
    change _ < 256 ^ 32 at bound
    rwa [decode, ofLE_toLE, Nat.mod_eq_of_lt bound] at decoded
  · intro r
    have h : ∀ n : Fin 4, nativeSaved (BitVec.ofNat 5 (19 + n.val)).toNat = true := by decide +kernel
    exact ((site.product_frame s).regs _ (h r)).trans (site.keeps_saved s r)

end Crypto.Secp256k1.ModPow.ARM64
