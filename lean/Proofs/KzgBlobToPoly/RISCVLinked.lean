import Proofs.KzgBlobToPoly.RISCVInvocation
import Proofs.Poly1305.RISCV64AeadSailSchedule

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution CodeGrants loaded)

inductive Path (base : Addr) : CPU → List (List Access) → CPU → Prop
  | nil (s : CPU) : Path base s [] s
  | cons {s t out : CPU} {ops : List Op} {a b : List (List Access)} (image : Image)
      (block : Replay image.bytes (image.address base) s ops a t)
      (rest : Path base t b out) : Path base s (a ++ b) out

theorem Path.append {base : Addr} {s m t : CPU} {a b : List (List Access)}
    (one : Path base s a m) (other : Path base m b t) : Path base s (a ++ b) t := by
  induction one with
  | nil => exact other
  | cons image block _ ih =>
    rw [List.append_assoc]
    exact .cons image block (ih other)

theorem Path.single {base : Addr} {s t : CPU} {ops : List Op} {trace : List (List Access)} (i : Image)
    (block : Replay i.bytes (i.address base) s ops trace t) : Path base s trace t := by
  have path := Path.cons i block (.nil t)
  simpa only [List.append_nil] using path

theorem Replay.preserved_permissions {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (run : Replay bytes base s ops events t)
    {borrows : BorrowScope} (grants : ScopedPermissions borrows s.mem) : ScopedPermissions borrows t.mem := by
  induction run with
  | nil => exact grants
  | step _ _ _ ih => exact ih (grants.preserved (Op.permissions _ _))

theorem Path.allowed {base : Addr} {s t : CPU} {events : List (List Access)}
    (path : Path base s events t) {borrows : BorrowScope} (permissions : ScopedPermissions borrows s.mem) :
    ∀ step ∈ events, ∀ access ∈ step, CallAccess borrows (memoryEvent access) := by
  induction path with
  | nil => simp
  | cons image block _ ih =>
    intro step belongs access member
    rcases List.mem_append.mp belongs with early | late
    · exact block.borrowed_accesses permissions step early access member
    · exact ih (Replay.preserved_permissions block permissions) step late access member

private theorem block_keeps_code {program bytes : List (Array UInt8)} {base entry : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (block : Replay program base s ops events t)
    (grants : CodeGrants bytes entry s) (loadedCode : loaded bytes entry s) :
    CodeGrants bytes entry t ∧ loaded bytes entry t := by
  induction block with
  | nil => exact ⟨grants, loadedCode⟩
  | @step s out op tail events fetched allowed rest ih =>
    exact ih (grants.keep op) (Crypto.Poly1305.RISCV64.loaded_after_instruction loadedCode grants allowed)

theorem Path.keeps_code {base : Addr} {s t : CPU} {events : List (List Access)}
    (path : Path base s events t) {bytes : List (Array UInt8)} {entry : Addr}
    (code : CodeGrants bytes entry s) (image : loaded bytes entry s) :
    CodeGrants bytes entry t ∧ loaded bytes entry t := by
  induction path with
  | nil => exact ⟨code, image⟩
  | cons _ block _ ih =>
    obtain ⟨allowed, present⟩ := block_keeps_code block code image
    exact ih allowed present

end Crypto.Kzg.BlobToPoly.RISCV64
