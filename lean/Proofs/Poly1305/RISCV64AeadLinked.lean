import Proofs.Poly1305.RISCV64AeadEntry
import Proofs.ChaCha20.RISCV64LinkedScheduling

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr Access CPU BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Keccak256 (byteLength)

inductive AeadReplay (mode : AeadMode) (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | poly {s t : CPU} {events : List (List Access)}
      (run : LinkedReplay (aeadRoutines mode) base s events t) : AeadReplay mode base s events t
  | block {s t : CPU} {code : List Crypto.ChaCha20.RISCV64.Op} {events : List (List Access)}
      (run : Crypto.ChaCha20.RISCV64.BlockReplay (routineAddress base .chaCha20) s code events t)
      (platform : t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5) :
      AeadReplay mode base s events t
  | cipher {s t : CPU} {code : List Crypto.ChaCha20.RISCV64.Op} {events : List (List Access)}
      (run : Crypto.ChaCha20.RISCV64.LinkedExecution (routineAddress base .chaCha20) s code events t)
      (platform : t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5) :
      AeadReplay mode base s events t
  | append {s t u : CPU} {first last : List (List Access)}
      (front : AeadReplay mode base s first t) (back : AeadReplay mode base t last u) :
      AeadReplay mode base s (first ++ last) u

theorem AeadReplay.keeps_code {mode base s t events} (run : AeadReplay mode base s events t)
    {bytes : List (Array UInt8)} {address : Addr}
    (grant : CodeGrants bytes address s) (image : loaded bytes address s) :
    CodeGrants bytes address t ∧ loaded bytes address t := by
  induction run with
  | poly path => exact path.keeps_code grant image
  | block path platform =>
    clear platform
    induction path with
    | nil => exact ⟨grant, image⟩
    | @step s out op ops events _ allowed _ ih =>
      exact ih (grant.keep (.core op)) (loaded_after_instruction image grant (op := .core op) allowed)
  | cipher path platform =>
    clear platform
    induction path with
    | nil => exact ⟨grant, image⟩
    | @step s out op ops events _ allowed _ ih =>
      exact ih (grant.keep (.core op)) (loaded_after_instruction image grant (op := .core op) allowed)
  | append _ _ a b =>
    obtain ⟨grant', image'⟩ := a grant image
    exact b grant' image'

private theorem permissions_of_poly {routines base s t events} (run : LinkedReplay routines base s events t) :
    ∀ p, t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => intro p; rfl
  | step _ _ _ _ ih => exact fun p => (ih p).trans (Op.permissions _ _ p)

theorem AeadReplay.permissions {mode base s t events} (run : AeadReplay mode base s events t) :
    ∀ p, t.mem.perm p = s.mem.perm p := by
  induction run with
  | poly path => exact permissions_of_poly path
  | block path platform =>
    clear platform
    induction path with
    | nil => intro p; rfl
    | step _ _ _ ih => exact fun p => (ih p).trans (Crypto.ChaCha20.RISCV64.Op.perm _ _ p)
  | cipher path platform =>
    clear platform
    induction path with
    | nil => intro p; rfl
    | step _ _ _ ih => exact fun p => (ih p).trans (Crypto.ChaCha20.RISCV64.Op.perm _ _ p)
  | append _ _ a b => exact fun p => (b p).trans (a p)

theorem AeadReplay.borrowed_accesses {mode base s t events}
    (run : AeadReplay mode base s events t) {scope : BorrowScope} (rights : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction run with
  | poly path => exact path.borrowed_accesses rights
  | block path _ => exact path.borrowed_accesses rights
  | cipher path _ => exact path.borrowed_accesses rights
  | append path _ first last =>
    have preserved := rights.preserved path.permissions
    intro e m a h
    rcases List.mem_append.mp m with l | r
    · exact first rights e l a h
    · exact last preserved e r a h

inductive AeadSchedule (mode : AeadMode) (base : Addr) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | poly {tick : Nat} {s t : CPU} {events : List (List Access)}
      (run : LinkedSchedule (aeadRoutines mode) base schedule tick s events t) :
      AeadSchedule mode base schedule tick s events t
  | block {tick : Nat} {s t : CPU} {code : List Crypto.ChaCha20.RISCV64.Op} {events : List (List Access)}
      (run : Crypto.ChaCha20.RISCV64.ScheduledBlockExecution (routineAddress base .chaCha20) schedule tick s code events t) :
      AeadSchedule mode base schedule tick s events t
  | cipher {tick : Nat} {s t : CPU} {code : List Crypto.ChaCha20.RISCV64.Op} {events : List (List Access)}
      (run : Crypto.ChaCha20.RISCV64.ScheduledLinkedExecution (routineAddress base .chaCha20) schedule tick s code events t) :
      AeadSchedule mode base schedule tick s events t
  | append {tick : Nat} {s t u : CPU} {first last : List (List Access)}
      (front : AeadSchedule mode base schedule tick s first t)
      (back : AeadSchedule mode base schedule (tick + first.length) t last u) :
      AeadSchedule mode base schedule tick s (first ++ last) u

theorem AeadReplay.scheduled {mode base s u events}
    (run : AeadReplay mode base s events u) {P : Addr → Prop}
    (schedule : MemorySchedule P)
    (image : ∀ r ∈ aeadRoutines mode, ∀ j < byteLength (routineInstructions r),
      P (routineAddress base r + BitVec.ofNat 64 j))
    (block : ∀ j < Crypto.ChaCha20.RISCV64.blockSize, P (routineAddress base .chaCha20 + BitVec.ofNat 64 j))
    (xor : ∀ j < Crypto.ChaCha20.RISCV64.xorSize, P ((routineAddress base .chaCha20 +
      BitVec.ofNat 64 Crypto.ChaCha20.RISCV64.xorOffset) + BitVec.ofNat 64 j))
    (tick : Nat) (t : CPU) (same : BorrowAgreement P s t)
    (within : ∀ e ∈ events, ∀ a ∈ e, a.Within P) :
    ∃ out, AeadSchedule mode base schedule tick t events out ∧ BorrowAgreement P u out := by
  induction run generalizing tick t with
  | poly path =>
    obtain ⟨out, actual, held⟩ := path.scheduled schedule tick same within image
    exact ⟨out, .poly actual, held⟩
  | block path _ =>
    obtain ⟨out, actual, held⟩ := path.scheduled schedule tick same within block
    exact ⟨out, .block actual, held⟩
  | cipher path _ =>
    obtain ⟨out, actual, held⟩ := path.scheduled schedule tick same within block xor
    exact ⟨out, .cipher actual, held⟩
  | @append s m u first last a b forward backward =>
    obtain ⟨mid, one, held⟩ := forward tick t same (fun e he => within e (List.mem_append_left _ he))
    obtain ⟨out, two, kept⟩ := backward (tick + first.length) mid held (fun e he => within e (List.mem_append_right _ he))
    exact ⟨out, .append one two, kept⟩

end Crypto.Poly1305.RISCV64
