import Proofs.SHA512Update.RISCV64ScheduledResult

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase NativeOp nativeInstruction)
open Crypto.Reference.SHA512Update (ethLibChain updateByteList)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency true in
theorem CallerMemory.serial_result {base s message extent}
    (c : CallerMemory base s message extent)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64) :
    let scope := updateScope base s extent
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    ∃ stage out, BorrowedPhase scope.protected s out ∧ ReturnResult s stage out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ scope.exclusive p → out.mem.cells p = s.mem.cells p) := by
  by_cases fresh : fill s = 0#64
  · by_cases short : freshCount s = 0#64
    · exact ⟨_, _, c.fresh_short_result fresh short fit⟩
    · exact ⟨_, _, c.fresh_direct_result fresh short fit⟩
  · by_cases short : (fill s).toNat + message.bytes.size < 128
    · exact ⟨_, _, c.partial_refill_result fresh short fit⟩
    · have enough := Nat.le_of_not_gt short
      by_cases aligned : (s.reg 11#5 + BitVec.ofNat 64 (message.offset + refillCount s)) &&& 7#64 = 0#64
      · exact ⟨_, _, c.aligned_result fresh enough aligned fit⟩
      · exact ⟨_, _, c.unaligned_result fresh enough aligned fit⟩

open Crypto.BlsFpSqrt.ARM64.Restricted (view)

set_option maxRecDepth 8192 in
theorem CallerMemory.scheduled_result {base s message extent}
    (c : CallerMemory base s message extent)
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
  obtain ⟨stage, out, path, abi, state, ethereum, _⟩ := c.serial_result fit
  exact c.transport_result path abi fit state ethereum env tick actual same machine board initial

end Crypto.SHA512Update.RISCV64
