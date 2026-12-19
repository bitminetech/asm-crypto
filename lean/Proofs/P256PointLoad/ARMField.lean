import Proofs.Ed25519ScalarMul.ARM64Trace
import Proofs.Secp256k1ModSub.ARMSerial
import Proofs.KzgFrMul.ARMTrace

import Proofs.P256PointLoad.ARMCallCode
import Proofs.P256PointLoad.Arithmetic
import Proofs.P256ModMul.ARMEqual
import Proofs.ModularAdd.ARMEqual
import Proofs.ModularSub.ARMEqual
import Proofs.ARM64.LinkedExecution

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.P256.ModAdd (Words selectLimbs selectLimbs_value subtractResidues subtractResidues_value)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 25000
set_option maxHeartbeats 9500000

def fieldValue (operation : FieldOp) (m a b : Nat) : Nat :=
  match operation with
  | .mul => Crypto.P256.ModMul.referenceValue m a b
  | .add => (a + b) % m
  | .sub => (a + m - b) % m

def fieldRead (s : State) (register : Arm64.Reg) : Words := readLimbs s.mem (s.readReg64 register)

def fieldCode : FieldOp → List Instr
  | .mul => Crypto.Ed25519.ScalarMul.ARM64.code
  | .add => Crypto.Ed25519.ScalarAdd.ARM64.code
  | .sub => Crypto.Secp256k1.ModSub.ARM64.code

def fieldImage (base : BitVec 64) (operation : FieldOp) : Arm64.Program :=
  let addr := base + childOffset operation
  match operation with
  | .mul => Crypto.Ed25519.ScalarMul.ARM64.program addr
  | .add => Crypto.Ed25519.ScalarAdd.ARM64.program addr
  | .sub => Crypto.Secp256k1.ModSub.ARM64.program addr

def fieldAccess (operation : FieldOp) (s : State) : Prop :=
  match operation with
  | .mul => Crypto.P256.ModMul.ARM64.Operands (Crypto.Ed25519.ScalarMul.ARM64.reordered s)
  | .add => Crypto.Ed25519.ScalarAdd.ARM64.Access s
  | .sub => Crypto.Ed25519.ScalarAdd.ARM64.Access s

def fieldRun (operation : FieldOp) (s : State) : State := runDecoded (fieldCode operation) s

structure FieldEffect (operation : FieldOp) (s t : State) (value : Words) : Prop where
  memory : t.mem = writeLimbs s.mem (s.readReg64 .x3) value
  value : value.value = fieldValue operation (fieldRead s .x2).value (fieldRead s .x0).value (fieldRead s .x1).value
  live : t.status = s.status
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  success : t.readReg64 .x0 = 0#64
  nonvolatile : RegisterFrame nativeSaved s t

private theorem field_registers (operation : FieldOp) (s : State) :
    RegisterFrame nativeSaved s (fieldRun operation s) := by
  cases operation <;> exact decoded_register_frame _ _ _ (by decide +kernel)

private theorem decode_limbs (w : Words) : ofLE (toLE 32 w.value) = w.value := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

theorem field_effect (operation : FieldOp) (s : State) (grant : fieldAccess operation s)
    (left : (fieldRead s .x0).value < (fieldRead s .x2).value)
    (right : (fieldRead s .x1).value < (fieldRead s .x2).value) :
    ∃ value, FieldEffect operation s (fieldRun operation s) value := by
  cases operation with
  | mul =>
    obtain ⟨value, memory, encoded, pc, status, success⟩ := Crypto.Ed25519.ScalarMul.ARM64.serial s grant
    let m := (fieldRead s .x2).value
    let a := (fieldRead s .x0).value
    let b := (fieldRead s .x1).value
    have original : toLE 32 value.value = Crypto.P256.ModMul.referenceBytes (toLE 32 m) (toLE 32 a) (toLE 32 b) := encoded
    rw [Crypto.P256.ModMul.referenceBytes, decode_limbs, decode_limbs, decode_limbs] at original
    have equation := congrArg ofLE original
    have positive : 0 < m := Nat.zero_lt_of_lt left
    have positiveInt : 0 < (m : Int) := by exact_mod_cast positive
    let product : Int := (a : Int) * (b : Int) * Crypto.P256.ModMul.radix.gcdA m
    have nonneg := Int.emod_nonneg product (ne_of_gt positiveInt)
    have remainder := Int.emod_lt_of_pos product positiveInt
    have lessModulus : Crypto.P256.ModMul.referenceValue m a b < m := by
      unfold Crypto.P256.ModMul.referenceValue
      exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg nonneg]; exact remainder)
    have bound : Crypto.P256.ModMul.referenceValue m a b < 256 ^ 32 :=
      lessModulus.trans (fieldRead s .x2).value_lt
    rw [decode_limbs, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt bound] at equation
    have valueEq : value.value = Crypto.P256.ModMul.referenceValue m a b := equation
    exact ⟨value, memory, valueEq, status, pc,
      Crypto.Kzg.FrMul.ARM64.checkStack s Crypto.Ed25519.ScalarMul.ARM64.code (by decide +kernel),
      success, field_registers .mul s⟩
  | add =>
    let value := selectLimbs (fieldRead s .x0) (fieldRead s .x1) (fieldRead s .x2)
    obtain ⟨memory, active, pc, stack, success⟩ := Crypto.Ed25519.ScalarAdd.ARM64.serial_effect s grant
    exact ⟨value, memory, selectLimbs_value _ _ _ left right, active, pc, stack, success, field_registers .add s⟩
  | sub =>
    let value := subtractResidues (fieldRead s .x0) (fieldRead s .x1) (fieldRead s .x2)
    obtain ⟨memory, active, pc, stack, success⟩ := Crypto.Secp256k1.ModSub.ARM64.serial_effect s grant
    exact ⟨value, memory, subtractResidues_value _ _ _ left right, active, pc, stack, success, field_registers .sub s⟩

theorem field_replay {base : BitVec 64} {s : State} {operation : FieldOp}
    (entry : s.pc = base + childOffset operation) (image : (fieldImage base operation).CodeLoaded s.mem)
    (active : (fieldRun operation s).status = .Running) :
    ∃ events, Replay (fieldImage base operation) s (fieldCode operation) events (fieldRun operation s) := by
  cases operation with
  | mul =>
    have pc : s.pc = base + childOffset .mul + BitVec.ofNat 64 0 := by simpa using entry
    exact fragment_replay Crypto.Ed25519.ScalarMul.ARM64.checkedCode.2 pc image active
  | add =>
    have pc : s.pc = base + childOffset .add + BitVec.ofNat 64 0 := by simpa using entry
    exact fragment_replay Crypto.Ed25519.ScalarAdd.ARM64.verified_code.2.1 pc image active
  | sub =>
    have pc : s.pc = base + childOffset .sub + BitVec.ofNat 64 0 := by simpa using entry
    exact fragment_replay Crypto.Secp256k1.ModSub.ARM64.verified_code.2.1 pc image active

end Crypto.P256.PointLoad.ARM64
