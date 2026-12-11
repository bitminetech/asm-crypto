import Proofs.SHA512Update.RISCV64PublicRefill

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction)
open Crypto.SHA512Update.ARM64 (readInput)

theorem serial_matched {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (fitS : (readInput s.mem (s.reg 10#5)).count.toNat + m.bytes.size < 2^64)
    (fitT : (readInput t.mem (t.reg 10#5)).count.toNat + n.bytes.size < 2^64) :
    ∃ events outS outT, BorrowedSailTrace (updateScope base s ex).protected s events outS ∧
      BorrowedSailTrace (updateScope base t ey).protected t events outT := by
  by_cases empty : fill s = 0#64
  · by_cases short : freshCount s = 0#64
    · obtain ⟨events, ls, lt, _⟩ := fresh_short_matched left right pub empty short
      exact ⟨events, _, _, ls, lt⟩
    · obtain ⟨events, ls, lt, _⟩ := fresh_direct_matched left right pub empty short
      exact ⟨events, _, _, ls, lt⟩
  · by_cases smaller : (fill s).toNat + m.bytes.size < 128
    · obtain ⟨events, ls, lt, _⟩ := partial_refill_matched left right pub empty smaller
      exact ⟨events, _, _, ls, lt⟩
    · have enough := Nat.le_of_not_gt smaller
      by_cases aligned : (s.reg 11#5 + BitVec.ofNat 64 (m.offset + refillCount s)) &&& 7#64 = 0#64
      · obtain ⟨events, ls, lt, _⟩ := aligned_refill_matched left right pub empty enough aligned fitS fitT
        exact ⟨events, _, _, ls, lt⟩
      · obtain ⟨events, ls, lt, _⟩ := unaligned_refill_matched left right pub empty enough aligned fitS fitT
        exact ⟨events, _, _, ls, lt⟩

theorem scheduled_matched {base s t m n ex ey}
    (left : CallerMemory base s m ex) (right : CallerMemory base t n ey) (pub : PublicEntry s t)
    (fitS : (readInput s.mem (s.reg 10#5)).count.toNat + m.bytes.size < 2^64)
    (fitT : (readInput t.mem (t.reg 10#5)).count.toNat + n.bytes.size < 2^64)
    (envS : MemorySchedule (updateScope base s ex).protected) (envT : MemorySchedule (updateScope base t ey).protected)
    (tickS tickT : Nat) (actualS actualT : CPU) (machineS machineT : Machine)
    (sameS : BorrowAgreement (updateScope base s ex).protected s (view (updateScope base s ex) actualS))
    (sameT : BorrowAgreement (updateScope base t ey).protected t (view (updateScope base t ey) actualT))
    (boardS : ScalarBoard machineS) (boardT : ScalarBoard machineT)
    (initialS : StateAgrees machineS actualS) (initialT : StateAgrees machineT actualT) :
    ∃ events nextS nextT outS outT,
      OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses envS tickS machineS actualS events nextS outS ∧
      OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses envT tickT machineT actualT events nextT outT := by
  obtain ⟨events, _, _, ls, lt⟩ := serial_matched left right pub fitS fitT
  obtain ⟨_, _, xs, _, _, _, _⟩ := ls.scheduleAmbient envS tickS actualS sameS machineS boardS initialS
  obtain ⟨_, _, xt, _, _, _, _⟩ := lt.scheduleAmbient envT tickT actualT sameT machineT boardT initialT
  exact ⟨events, _, _, _, _, xs, xt⟩

end Crypto.SHA512Update.RISCV64
