import Proofs.BlsFpSqrt.RISCVStandardCalls
import Proofs.BlsFpPow.RISCVStandardLinkedSail
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution loaded)
open Crypto.Keccak256 (byteLength)

inductive Image
  | sqrt | multiply

def Image.bytes : Image → List (Array UInt8)
  | .sqrt => Crypto.BlsFpSqrt.Standard.riscvInstructions
  | .multiply => Crypto.BlsFpMul.Standard.riscvInstructions

def Image.address (base : Addr) : Image → Addr
  | .sqrt => base
  | .multiply => calleeBase base 1

structure Placement (base : Addr) (scope : BorrowScope) where
  image : ∀ (i : Image) j, j < byteLength i.bytes + 2 →
    scope.protected (i.address base + BitVec.ofNat 64 j)
  power : Crypto.BlsFpPow.RISCV64.Standard.CodeHeld (calleeBase base 0) scope.protected
  ram : ∀ p, scope.protected p → RAMWindow p 1

inductive Native (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | done (s : CPU) : Native base s [] s
  | block {s t out : CPU} {front back : List (List Access)} {ops : List Op}
      (i : Image) (code : loaded i.bytes (i.address base) s)
      (place : ChunkCodePlacement i.bytes (i.address base) s.mem)
      (execute : Replay i.bytes (i.address base) s ops front t)
      (tail : Native base t back out) : Native base s (front ++ back) out
  | power {s t out : CPU} {front back : List (List Access)}
      (execute : Crypto.BlsFpPow.RISCV64.Standard.Native (calleeBase base 0) s front t)
      (tail : Native base t back out) : Native base s (front ++ back) out

theorem Native.append {base : Addr} {s t u : CPU} {a b : List (List Access)}
    (before : Native base s a t) (after : Native base t b u) : Native base s (a ++ b) u := by
  induction before with
  | done => exact after
  | block i old place front _ ih => simpa only [List.append_assoc] using Native.block i old place front (ih after)
  | power main _ ih => simpa only [List.append_assoc] using Native.power main (ih after)

theorem Native.perm {base : Addr} {s t : CPU} {events : List (List Access)}
    (walk : Native base s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction walk with
  | done => rfl
  | block _ _ _ run _ ih => exact ih.trans (Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm run p)
  | power run _ ih => exact ih.trans (run.perm p)

theorem Native.borrowed {base : Addr} {s t : CPU} {events : List (List Access)}
    (walk : Native base s events t) {scope : BorrowScope} (perms : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction walk with
  | done => simp
  | block _ _ _ run _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with first | later
    · exact run.borrowed_accesses perms e first
    · exact ih (perms.preserved (Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm run)) e later
  | power run _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with first | later
    · exact run.borrowed perms e first
    · exact ih (perms.preserved run.perm) e later

inductive Scheduled (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | done (tick : Nat) (s : CPU) : Scheduled base env tick s [] s
  | block {tick : Nat} {s t out : CPU} {front back : List (List Access)} {ops : List Op}
      (i : Image) (code : loaded i.bytes (i.address base) s)
      (place : ChunkCodePlacement i.bytes (i.address base) s.mem)
      (execute : ScheduledExecution i.bytes (i.address base) env tick s ops front t)
      (tail : Scheduled base env (tick + front.length) t back out) :
      Scheduled base env tick s (front ++ back) out
  | power {tick : Nat} {s t out : CPU} {front back : List (List Access)}
      (execute : Crypto.BlsFpPow.RISCV64.Standard.Scheduled (calleeBase base 0) env tick s front t)
      (tail : Scheduled base env (tick + front.length) t back out) :
      Scheduled base env tick s (front ++ back) out

private theorem agrees_image {base : Addr} {scope : BorrowScope} {s t : CPU} (held : Placement base scope)
    (agreement : BorrowAgreement scope.protected s t) (i : Image)
    (code : loaded i.bytes (i.address base) s) (place : ChunkCodePlacement i.bytes (i.address base) s.mem) :
    loaded i.bytes (i.address base) t ∧ ChunkCodePlacement i.bytes (i.address base) t.mem := by
  refine ⟨?_, ⟨place.window, ?_, place.packed⟩⟩
  · intro j length
    have contents := agreement.memory _ (held.image i j (by omega))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ contents.symm)).trans (code j length)
  · exact (canExec_cells_eq _ _ _ _ (fun j h => agreement.memory _ (held.image i j h))).symm.trans place.executable

theorem Native.schedule {base : Addr} {scope : BorrowScope} {s out : CPU} {events : List (List Access)}
    (path : Native base s events out) (env : MemorySchedule scope.protected) (held : Placement base scope)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) (tick : Nat) (actual : CPU)
    (same : BorrowAgreement scope.protected s actual) :
    ∃ final, Scheduled base env tick actual events final ∧ BorrowAgreement scope.protected out final := by
  induction path generalizing tick actual with
  | done => exact ⟨actual, .done tick actual, same⟩
  | @block s t out front back ops i code place execute tail ih =>
    have image := agrees_image held same i code place
    obtain ⟨mid, first, relation⟩ := execute.scheduled env tick same
      (fun e h a present => within_scope (rights e (List.mem_append_left _ h) a present))
      (fun j fits => held.image i j (by omega))
    obtain ⟨final, remaining, output⟩ := ih (fun e h => rights e (List.mem_append_right _ h))
      (tick + front.length) mid relation
    exact ⟨final, .block i image.1 image.2 first remaining, output⟩
  | @power s t out front back execute tail ih =>
    obtain ⟨mid, first, relation⟩ := execute.schedule env held.power
      (fun e h => rights e (List.mem_append_left _ h)) tick actual same
    obtain ⟨final, remaining, output⟩ := ih (fun e h => rights e (List.mem_append_right _ h))
      (tick + front.length) mid relation
    exact ⟨final, .power first remaining, output⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
