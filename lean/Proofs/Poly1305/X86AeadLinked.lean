import Proofs.Poly1305.X86AeadEntry
import Proofs.ChaCha20.X86XorEqual

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

inductive AeadReplay (mode : AeadMode) (base : Val) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | poly {s t : Cpu} {events : List Event}
      (run : LinkedReplay (aeadRoutines mode) base authority s events t) :
      AeadReplay mode base authority s events t
  | block {s t : Cpu} {events : List Event}
      (run : Crypto.ChaCha20.X86_64.BlockReplay (routineAddress base .chaCha20) authority s
        Crypto.ChaCha20.X86_64.blockPath events t)
      (live : t.ms = none) : AeadReplay mode base authority s events t
  | cipher {s t : Cpu} {code : List Instr} {events : List Event}
      (run : Crypto.ChaCha20.X86_64.LinkedReplay (routineAddress base .chaCha20) authority s code events t)
      (live : t.ms = none) : AeadReplay mode base authority s events t
  | append {s t u : Cpu} {first last : List Event}
      (front : AeadReplay mode base authority s first t) (back : AeadReplay mode base authority t last u) :
      AeadReplay mode base authority s (first ++ last) u

theorem AeadReplay.borrowed_accesses {mode base authority s t events}
    (run : AeadReplay mode base authority s events t) {scope : BorrowScope} (rights : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | poly run => exact run.borrowed_accesses rights
  | block run _ => exact run.borrowed_accesses rights
  | cipher run _ => exact run.borrowed_accesses rights
  | append _ _ first last =>
    intro e m
    rcases List.mem_append.mp m with l | r
    · exact first e l
    · exact last e r

private theorem block_readonly {base authority s out code events}
    (run : Crypto.ChaCha20.X86_64.BlockReplay base authority s code events out)
    (p : Val) (readonly : ¬authority.writable p) : out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s out i tail trace accesses live fetched form observed permitted _ ih =>
    refine ih.trans (Crypto.ChaCha20.X86_64.block_memory_outside i s form live accesses observed p ?_)
    intro a present write covered
    exact readonly (by simpa only [write, if_true] using (permitted.2 a present p covered).2)

theorem AeadReplay.keeps_unwritable {mode base authority s t events}
    (run : AeadReplay mode base authority s events t) (p : Val) (readonly : ¬authority.writable p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | poly run => exact run.keeps_unwritable p readonly
  | block run _ => exact block_readonly run p readonly
  | cipher run _ => exact run.keeps_unwritable p readonly
  | append _ _ first last => exact last.trans first

inductive AeadSchedule (mode : AeadMode) (base : Val) (authority : Authority)
    {scope : BorrowScope} (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | poly {tick : Nat} {s t : Cpu} {events : List Event}
      (run : LinkedSchedule (aeadRoutines mode) base authority env tick s events t) :
      AeadSchedule mode base authority env tick s events t
  | block {tick : Nat} {s t : Cpu} {events : List Event}
      (run : Crypto.ChaCha20.X86_64.ScheduledBlockExecution (routineAddress base .chaCha20) authority env tick s events t) :
      AeadSchedule mode base authority env tick s events t
  | cipher {tick : Nat} {s t : Cpu} {events : List Event}
      (run : Crypto.ChaCha20.X86_64.ScheduledLinkedExecution (routineAddress base .chaCha20) authority env tick s events t) :
      AeadSchedule mode base authority env tick s events t
  | append {tick : Nat} {s t u : Cpu} {first last : List Event}
      (front : AeadSchedule mode base authority env tick s first t)
      (back : AeadSchedule mode base authority env (tick + first.length) t last u) :
      AeadSchedule mode base authority env tick s (first ++ last) u

theorem AeadReplay.scheduled {mode base authority s t events}
    (run : AeadReplay mode base authority s events t) {scope : BorrowScope}
    (env : Environment scope) (rights : ScopedAuthority scope authority)
    (code : ∀ r ∈ aeadRoutines mode, ∀ j < Crypto.Keccak256.byteLength (routineInstructions r),
      scope.protected (routineAddress base r + BitVec.ofNat 64 j))
    (block : ∀ j < Crypto.ChaCha20.X86_64.blockSize,
      scope.protected ((routineAddress base .chaCha20 + BitVec.ofNat 64 j)))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, AeadSchedule mode base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | poly run =>
    obtain ⟨out, actual, holds⟩ := run.scheduled env rights code tick m same
    exact ⟨out, .poly actual, holds⟩
  | block run live =>
    obtain ⟨out, actual, holds⟩ := run.schedule env rights block tick m same live
    exact ⟨out, .block actual, holds⟩
  | cipher run live =>
    obtain ⟨out, actual, holds⟩ := run.schedule env rights tick m same live
    exact ⟨out, .cipher actual, holds⟩
  | @append s t u first last a b forward backward =>
    obtain ⟨mid, one, holds⟩ := forward tick m same
    obtain ⟨out, rest, kept⟩ := backward (tick + first.length) mid holds
    exact ⟨out, .append one rest, kept⟩

end Crypto.Poly1305.X86_64
