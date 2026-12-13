import Proofs.HMACSHA256.ARM64ScalarKeyBorrow
import Proofs.HMACSHA256.ARM64AcceleratedKeySchedule
import Proofs.HMACSHA256.ARM64FinishProfilePair

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Reference
open Crypto.ARM64.CallFrame (State)
open KeyProfile (System armKey)

set_option maxRecDepth 8192

inductive EntryKeyPath (fast : Bool) (os : System) (base : Addr)
    (s : State) (input : ByteList) (extent : Nat) (authority : Authority) :
    List InstructionObservation → State → Prop where
  | short {out}
      (size : input.bytes.size ≤ 64)
      (run : RoutineLocalSteps (programAt (armKey os fast) base) s.cpu
        (acceleratedKeyShortTrace base s.cpu input) out.cpu) :
      EntryKeyPath fast os base s input extent authority (acceleratedKeyShortTrace base s.cpu input) out
  | long {entered after out} {hash}
      (size : 64 < input.bytes.size)
      (first : RoutineLocalSteps (programAt (armKey os fast) base) s.cpu
        (acceleratedKeyLongPrefix base s.cpu ++ [profileKeyBLTrace fast os base (s.cpu.sp - 96#64)]) entered.cpu)
      (sha : FinishSHAEntry fast (relocatedKeyTarget os fast base) entered.cpu input extent authority)
      (shaPC : entered.cpu.pc = relocatedKeyTarget os fast base)
      (shaSP : entered.cpu.sp = s.cpu.sp - 96#64)
      (shaSource : entered.cpu.readReg64 .x0 = s.cpu.readReg64 .x0)
      (shaDestination : entered.cpu.readReg64 .x1 = s.cpu.readReg64 .x1)
      (shaLink : entered.cpu.readReg64 .lr = base + 0x78#64)
      (hashRun : FinishSHAExecution fast (relocatedKeyTarget os fast base) entered after input hash)
      (last : RoutineLocalSteps (programAt (armKey os fast) base) after.cpu
        (acceleratedKeyReturnTrace base s.cpu) out.cpu) :
      EntryKeyPath fast os base s input extent authority
        ((acceleratedKeyLongPrefix base s.cpu ++ [profileKeyBLTrace fast os base (s.cpu.sp - 96#64)]) ++
          hash ++ acceleratedKeyReturnTrace base s.cpu) out

theorem EntryKeyPath.same_trace {fast os base s t a b n m auth auth' xs ys out other}
    (left : EntryKeyPath fast os base s a n auth xs out)
    (right : EntryKeyPath fast os base t b m auth' ys other)
    (same : AcceleratedKeySamePublic s.cpu t.cpu a b) : xs = ys := by
  obtain ⟨sp, link, source, dest, offset, count⟩ := same
  cases left with
  | short size first =>
    cases right with
    | short => exact accelerated_key_short_public _ ⟨sp, link, source, dest, offset, count⟩
    | long size' => omega
  | long size _ sha _ stk src dst lr ran _ =>
    cases right with
    | short size' => omega
    | long size' _ sha' _ stk' src' dst' lr' ran' _ =>
      have hash := ran.same_trace ran' sha sha'
        (src.trans (source.trans src'.symm)) (dst.trans (dest.trans dst'.symm))
        (stk.trans ((congrArg (· - 96#64) sp).trans stk'.symm)) (lr.trans lr'.symm)
        offset count
      simp only [hash, acceleratedKeyLongPrefix, acceleratedKeyClearTrace, acceleratedKeyReturnTrace,
        sp, link, source, dest]

end Crypto.HMACSHA256.ARM64
