import Proofs.SHA512Update.RISCV64UnalignedResult
import Proofs.SHA512Update.RISCV64AlignedResult
import Proofs.SHA512Update.RISCV64PartialRefillResult
import Proofs.SHA512Update.RISCV64FreshDirectResult
import Proofs.SHA512Update.RISCV64FreshShortResult

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase NativeOp nativeInstruction)
open Crypto.SHA512Update.ARM64 (readInput read_chain_word StateMatches)
open Crypto.Reference.SHA512Update (updateByteList ethLibChain)
open Crypto.ChaCha20 (readBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure CallerABI (entry out : CPU) : Prop where
  pc : out.pc = entry.reg 1#5
  stack : out.reg 2#5 = entry.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    entry.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register

theorem readInput_matches {base s message extent} (c : CallerMemory base s message extent)
    {a b : Arm64.Memory} (cells : ∀ p, (contextRegion s).Contains p → a.cells p = b.cells p) :
    StateMatches a (s.reg 10#5) (readInput b (s.reg 10#5)) := by
  let ctx := s.reg 10#5
  have byte (i : Nat) (fit : i < 200) :
      a.cells (ctx + BitVec.ofNat 64 i) = b.cells (ctx + BitVec.ofNat 64 i) :=
    cells _ (caller_region_contains_offset _ c.context_valid i fit)
  have words : (readInput a ctx).chain = (readInput b ctx).chain := by
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let word : Fin 8 := ⟨i, hi⟩
    change (readInput a ctx).chain.words.get word = (readInput b ctx).chain.words.get word
    rw [read_chain_word, read_chain_word]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact byte _ (by have := word.isLt; have := j.isLt; omega)
  have count : (readInput a ctx).count = (readInput b ctx).count := by
    change a.read64 (ctx + 64#64) = b.read64 (ctx + 64#64)
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact byte _ (by have := j.isLt; omega)
  have tail : (readInput a ctx).tail.toArray = (readInput b ctx).tail.toArray := by
    apply Array.ext
    · rw [Vector.size_toArray, Vector.size_toArray]
      exact congrArg (fun n : Addr => n.toNat % 128) count
    · intro i ha hb
      have short : i < 128 := by rw [Vector.size_toArray] at ha; omega
      apply UInt8.toBitVec_inj.mp
      change ((readBytes a (ctx + 72#64) ((readInput a ctx).count.toNat % 128)).toArray[i]'ha).toBitVec =
        ((readBytes b (ctx + 72#64) ((readInput b ctx).count.toNat % 128)).toArray[i]'hb).toBitVec
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
      exact read8_of_cell _ (byte (72 + i) (by omega))
  exact ⟨words, count, tail⟩

theorem restricted_input (scope : Crypto.Baseline.BorrowScope) (mem : Arm64.Memory) (ctx : Addr) :
    readInput (restrictMem scope mem) ctx = readInput mem ctx := by
  have bytes (p : Addr) (n : Nat) : readBytes (restrictMem scope mem) p n = readBytes mem p n := by
    apply Vector.ext
    intro j hj
    apply UInt8.toBitVec_inj.mp
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
    exact Crypto.BlsFpSqrt.ARM64.Restricted.restricted_read8 _ _ _
  simp only [readInput, bytes]
  generalize h : (restrictMem scope mem).read64 (ctx + 64#64) = v
  have same := (Crypto.BlsFpSqrt.ARM64.Restricted.restricted_read64 scope mem (ctx + 64#64)).symm.trans h
  exact same ▸ rfl

theorem CallerMemory.transport_result {base s message extent stage out}
    (c : CallerMemory base s message extent)
    (replay : BorrowedPhase (updateScope base s extent).protected s out)
    (serialABI : ReturnResult s stage out)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64)
    (result : StateMatches out.mem (s.reg 10#5) (updateByteList (readInput s.mem (s.reg 10#5)) message fit).2)
    (ethereum : (readInput out.mem (s.reg 10#5)).chain = ethLibChain (readInput s.mem (s.reg 10#5)) message.bytes.data)
    (env : MemorySchedule (updateScope base s extent).protected) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement (updateScope base s extent).protected s (view (updateScope base s extent) actual))
    (machine : Machine) (board : ScalarBoard machine) (initial : StateAgrees machine actual) :
    let scope := updateScope base s extent
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    ∃ events next final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick machine actual events next final ∧ StateAgrees next final ∧ SystemRegistersAgree machine next ∧
      CallerABI actual final ∧ StateMatches final.mem ctx (updateByteList input message fit).2 ∧
      (readInput final.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  let scope := updateScope base s extent
  let ctx := s.reg 10#5
  obtain ⟨events, next, final, schedule, agree, retained, system, shared⟩ :=
    native_schedule replay env tick actual same machine board initial
  have initialReg (r : Crypto.RISCV64.Reg) : s.reg r = actual.reg r := by
    unfold CPU.reg
    rw [same.registers]
    rfl
  have finalReg (r : Crypto.RISCV64.Reg) : out.reg r = final.reg r := by
    unfold CPU.reg
    rw [retained.registers]
    rfl
  have abi : CallerABI actual final :=
    ⟨retained.pc.symm.trans (serialABI.pc.trans (initialReg _)),
      (finalReg _).symm.trans (serialABI.stack.trans (initialReg _)),
      (finalReg _).symm.trans serialABI.status, fun i =>
      (finalReg _).symm.trans ((serialABI.saved i).trans (initialReg _))⟩
  have observed := readInput_matches c (fun p hit => (retained.memory p (.inr (.inl hit))).symm)
  change StateMatches (restrictMem scope final.mem) ctx (readInput out.mem ctx) at observed
  have sameChain : (readInput final.mem ctx).chain = (readInput out.mem ctx).chain :=
    (congrArg (·.chain) (restricted_input scope final.mem ctx)).symm.trans observed.chain
  have sameCount : (readInput final.mem ctx).count = (readInput out.mem ctx).count :=
    (congrArg (·.count) (restricted_input scope final.mem ctx)).symm.trans observed.count
  have sameTail : (readInput final.mem ctx).tail.toArray = (readInput out.mem ctx).tail.toArray :=
    (congrArg (·.tail.toArray) (restricted_input scope final.mem ctx)).symm.trans observed.tail
  exact ⟨events, next, final, schedule, agree, system, abi,
    ⟨sameChain.trans result.chain, sameCount.trans result.count, sameTail.trans result.tail⟩,
    sameChain.trans ethereum, shared⟩

theorem CallerMemory.fresh_short_scheduled {base s message extent}
    (c : CallerMemory base s message extent) (fresh : fill s = 0#64) (short : messageCount s >>> 7 = 0#64)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64)
    (env : MemorySchedule (updateScope base s extent).protected) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement (updateScope base s extent).protected s (view (updateScope base s extent) actual))
    (machine : Machine) (board : ScalarBoard machine) (initial : StateAgrees machine actual) :
    let scope := updateScope base s extent
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    ∃ events next final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick machine actual events next final ∧ StateAgrees next final ∧ SystemRegistersAgree machine next ∧
      CallerABI actual final ∧ StateMatches final.mem ctx (updateByteList input message fit).2 ∧
      (readInput final.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨path, abi, result, ethereum, _⟩ := c.fresh_short_result fresh short fit
  exact c.transport_result path abi fit result ethereum env tick actual same machine board initial

theorem CallerMemory.fresh_direct_scheduled {base s message extent}
    (c : CallerMemory base s message extent) (fresh : fill s = 0#64) (active : freshCount s ≠ 0#64)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64)
    (env : MemorySchedule (updateScope base s extent).protected) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement (updateScope base s extent).protected s (view (updateScope base s extent) actual))
    (machine : Machine) (board : ScalarBoard machine) (initial : StateAgrees machine actual) :
    let scope := updateScope base s extent
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    ∃ events next final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick machine actual events next final ∧ StateAgrees next final ∧ SystemRegistersAgree machine next ∧
      CallerABI actual final ∧ StateMatches final.mem ctx (updateByteList input message fit).2 ∧
      (readInput final.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨path, abi, result, ethereum, _⟩ := c.fresh_direct_result fresh active fit
  exact c.transport_result path abi fit result ethereum env tick actual same machine board initial

theorem CallerMemory.partial_refill_scheduled {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (short : (fill s).toNat + message.bytes.size < 128)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64)
    (env : MemorySchedule (updateScope base s extent).protected) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement (updateScope base s extent).protected s (view (updateScope base s extent) actual))
    (machine : Machine) (board : ScalarBoard machine) (initial : StateAgrees machine actual) :
    let scope := updateScope base s extent
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    ∃ events next final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick machine actual events next final ∧ StateAgrees next final ∧ SystemRegistersAgree machine next ∧
      CallerABI actual final ∧ StateMatches final.mem ctx (updateByteList input message fit).2 ∧
      (readInput final.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨path, abi, result, ethereum, _⟩ := c.partial_refill_result active short fit
  exact c.transport_result path abi fit result ethereum env tick actual same machine board initial

theorem CallerMemory.aligned_scheduled {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size)
    (aligned : (s.reg 11#5 + BitVec.ofNat 64 (message.offset + refillCount s)) &&& 7#64 = 0#64)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64)
    (env : MemorySchedule (updateScope base s extent).protected) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement (updateScope base s extent).protected s (view (updateScope base s extent) actual))
    (machine : Machine) (board : ScalarBoard machine) (initial : StateAgrees machine actual) :
    let scope := updateScope base s extent
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    ∃ events next final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick machine actual events next final ∧ StateAgrees next final ∧ SystemRegistersAgree machine next ∧
      CallerABI actual final ∧ StateMatches final.mem ctx (updateByteList input message fit).2 ∧
      (readInput final.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨path, abi, result, ethereum, _⟩ := c.aligned_result active enough aligned fit
  exact c.transport_result path abi fit result ethereum env tick actual same machine board initial

theorem CallerMemory.unaligned_scheduled {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size)
    (unaligned : (s.reg 11#5 + BitVec.ofNat 64 (message.offset + refillCount s)) &&& 7#64 ≠ 0#64)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64)
    (env : MemorySchedule (updateScope base s extent).protected) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement (updateScope base s extent).protected s (view (updateScope base s extent) actual))
    (machine : Machine) (board : ScalarBoard machine) (initial : StateAgrees machine actual) :
    let scope := updateScope base s extent
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    ∃ events next final, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick machine actual events next final ∧ StateAgrees next final ∧ SystemRegistersAgree machine next ∧
      CallerABI actual final ∧ StateMatches final.mem ctx (updateByteList input message fit).2 ∧
      (readInput final.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p) := by
  obtain ⟨path, abi, result, ethereum, _⟩ := c.unaligned_result active enough unaligned fit
  exact c.transport_result path abi fit result ethereum env tick actual same machine board initial

end Crypto.SHA512Update.RISCV64
