import Proofs.BlsFp2Sgn0.RISCVFlag
import Proofs.BlsFp2SignBit.RISCVStandardExterior

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (permission_frame)
open Crypto.BlsFp2SignBit.RISCV64.StandardCall (replay_permissions replay_outside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

inductive LinkedRun (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | done (s : CPU) : LinkedRun base s [] s
  | segment {s t u : CPU} {image : Image} {ops : List Op} {first rest : List (List Access)}
      (poly : image.poly) (part : Replay image.bytes (image.address base) s ops first t) (tail : LinkedRun base t rest u) :
      LinkedRun base s (first ++ rest) u
  | flag {s out : CPU} {tail : List (List Access)}
      (pc : s.pc = Image.flag.address base) (rest : LinkedRun base (flagOp.step s) tail out) :
      LinkedRun base s (flagEvents s ++ tail) out

theorem LinkedRun.append {base : Addr} {s t u : CPU} {a b : List (List Access)}
    (left : LinkedRun base s a t) (right : LinkedRun base t b u) : LinkedRun base s (a ++ b) u := by
  induction left with
  | done => exact right
  | segment poly first _ ih =>
    rw [List.append_assoc]
    exact .segment poly first (ih right)
  | flag pc _ ih =>
    rw [List.append_assoc]
    exact .flag pc (ih right)

theorem LinkedRun.permissions {base : Addr} {s t : CPU} {seen : List (List Access)}
    (run : LinkedRun base s seen t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | done => rfl
  | segment _ part _ ih => exact ih.trans (replay_permissions part p)
  | flag _ _ ih => exact ih

theorem LinkedRun.outside {base : Addr} {s t : CPU} {seen : List (List Access)}
    (run : LinkedRun base s seen t) (p : Addr) (apart : ∀ e ∈ seen, ∀ a ∈ e, ¬(memoryEvent a).writes p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | done => rfl
  | segment _ part _ ih =>
    exact (ih (fun e h a ha => apart e (List.mem_append_right _ h) a ha)).trans
      (replay_outside part p (fun e h a ha => apart e (List.mem_append_left _ h) a ha))
  | flag _ _ ih => exact ih (fun e h a ha => apart e (List.mem_append_right _ h) a ha)

theorem allowed_append {scope : BorrowScope} {a b : List (List Access)}
    (left : Allowed scope a) (right : Allowed scope b) : Allowed scope (a ++ b) := by
  intro e seen
  rcases List.mem_append.mp seen with here | there
  · exact left e here
  · exact right e there

theorem LinkedRun.allowed {base : Addr} (c : Invocation base) {s t : CPU} {events : List (List Access)}
    (run : LinkedRun base s events t) (initial : ScopedPermissions (scope base c.cpu) s.mem) :
    Allowed (scope base c.cpu) events := by
  induction run with
  | done => simp [Allowed]
  | segment _ part _ ih =>
    exact allowed_append (part.borrowed_accesses initial) (ih (permission_frame part initial))
  | flag pc _ ih => exact allowed_append (flag_allowed c pc) (ih initial)


private theorem allowed_first {scope : BorrowScope} {a b : List (List Access)}
    (h : Allowed scope (a ++ b)) : Allowed scope a :=
  fun e he => h e (List.mem_append_left _ he)

private theorem allowed_rest {scope : BorrowScope} {a b : List (List Access)}
    (h : Allowed scope (a ++ b)) : Allowed scope b :=
  fun e he => h e (List.mem_append_right _ he)

theorem LinkedRun.to_sail {base : Addr} {c : AmbientInvocation base} {env : c.Environment}
    {s t actual : CPU} {machine : Machine} {events : List (List Access)}
    (run : LinkedRun base s events t) (start : ScheduleState env s actual machine) (tick : Nat)
    (permitted : Allowed (scope base c.cpu) events) :
    ∃ out m, SailRun env.schedule tick machine actual events m out ∧ ScheduleState env t out m := by
  induction run generalizing actual machine tick with
  | done => exact ⟨_, _, .nil _ _ _, start⟩
  | @segment s t u image ops head rest poly proof tail ih =>
    obtain ⟨mid, next, ran, middle⟩ := schedule_fragment start image poly proof tick (allowed_first permitted)
    obtain ⟨out, m, exit, final⟩ := ih middle (tick + head.length) (allowed_rest permitted)
    exact ⟨out, m, ran.append exit, final⟩
  | @flag s out tail pc rest ih =>
    obtain ⟨mid, next, ran, middle⟩ := schedule_flag start pc tick (allowed_first permitted)
    obtain ⟨final, m, exit, last⟩ := ih middle (tick + (flagEvents s).length) (allowed_rest permitted)
    exact ⟨final, m, ran.append exit, last⟩

end Crypto.BlsFp2Sgn0.RISCV64
