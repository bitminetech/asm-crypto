import Proofs.BlsFpCanonical.RISCVStandardEqual
import Proofs.BlsFp2Sgn0.RISCVComponent
import Proofs.BlsFp2Sgn0.RISCVLinked
import Proofs.BlsFpCanonical.RISCVEqual

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU Reg BorrowAgreement memoryEvent)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpCanonical.RISCV64 (savedReg permission_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp2SignBit.RISCV64.StandardCall (rebase)

variable {base : Addr} {c : Invocation base} {upper : Bool} {actual : CPU}

inductive ScopedRun (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | done (s : CPU) : ScopedRun base s [] s
  | part {s t u : CPU} {image : ChildImage} {ops : List Op} {head tail : List (List Access)}
      (step : Replay image.bytes (image.address (canonicalBase base)) s ops head t)
      (rest : ScopedRun base t tail u) : ScopedRun base s (head ++ tail) u

private theorem ScopedRun.relocate {s t other : CPU} {events : List (List Access)} {footprint : BorrowScope}
    (run : ScopedRun base s events t) (permissions : ScopedPermissions footprint s.mem)
    (initial : BorrowAgreement footprint.protected s other)
    (holds : ∀ (image : ChildImage) i, i < byteLength image.bytes →
      footprint.protected (image.address (canonicalBase base) + BitVec.ofNat 64 i)) :
    ∃ out, LinkedRun base other events out ∧ BorrowAgreement footprint.protected t out ∧ Allowed footprint events := by
  induction run generalizing other with
  | done => exact ⟨_, .done _, initial, by simp [Allowed]⟩
  | @part s t u image ops head tail step _ ih =>
    obtain ⟨mid, proof, same⟩ := rebase step permissions initial (holds image)
    obtain ⟨out, finish, facts, allowed⟩ := ih (permission_frame step permissions) same
    refine ⟨out, .segment (image := .canonical image) trivial proof finish, facts, ?_⟩
    intro e present
    rcases List.mem_append.mp present with before | after
    · exact step.borrowed_accesses permissions _ before
    · exact allowed _ after

structure ComponentResult (g : ChildPoint c upper actual) (out : CPU) : Prop where
  bytes : (readLimbs out.mem (scratch c.cpu).base).bytes =
    Crypto.BlsFpCanonical.referenceBytes (readLimbs actual.mem (coefficient c.cpu upper).base).bytes
  statusCode : out.reg 10#5 = 0#64
  returns : out.pc = actual.reg 1#5
  stack : out.reg 2#5 = actual.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = actual.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = actual.reg r
  frame : ∀ p, ¬(childScope base actual).exclusive p → out.mem.cells p = actual.mem.cells p

def ComponentTrace (g : ChildPoint c upper actual) (seen : List (List Access)) : Prop :=
  ∃ a b d, Crypto.BlsFpCanonical.RISCV64.StandardCall.Path g.invocation a b d ∧ seen = a ++ b ++ d

theorem ComponentTrace.same_public {other : Invocation base} {right : CPU} {x y : List (List Access)}
    {g : ChildPoint c upper actual} {h : ChildPoint other upper right}
    (same : Crypto.BlsFpCanonical.RISCV64.StandardCall.SamePublic g.invocation h.invocation)
    (a : ComponentTrace g x) (b : ComponentTrace h y) : x = y := by
  obtain ⟨_, _, _, left, rfl⟩ := a
  obtain ⟨_, _, _, right, rfl⟩ := b
  exact Crypto.BlsFpCanonical.RISCV64.StandardCall.same_trace same left right

theorem ComponentTrace.length_le {g : ChildPoint c upper actual} {seen : List (List Access)}
    (trace : ComponentTrace g seen) : seen.length ≤ Crypto.BlsFpCanonical.RISCV64.StandardCall.stepBound := by
  obtain ⟨_, _, _, path, rfl⟩ := trace
  simp only [List.length_append, path.wrapper.event_count, path.inner.event_count, path.tail.event_count,
    Crypto.BlsFpCanonical.RISCV64.StandardCall.stepBound, Nat.le_refl]

attribute [local irreducible] Crypto.BlsFpCanonical.RISCV64.StandardCall.finished

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem ChildPoint.native (g : ChildPoint c upper actual) :
    ∃ out seen, LinkedRun base actual seen out ∧ ComponentResult g out ∧ ComponentTrace g seen := by
  let child := g.invocation
  obtain ⟨product, multiplication⟩ := child.native_mul
  obtain ⟨a, b, d, run⟩ := Crypto.BlsFpCanonical.RISCV64.StandardCall.native_path child product multiplication
  let finish := Crypto.BlsFpCanonical.RISCV64.StandardCall.finished child.cpu
  have pieces : ScopedRun base child.cpu (a ++ (b ++ (d ++ []))) finish :=
    .part (image := .canonical) run.wrapper (.part (image := .multiply) run.inner
      (.part (image := .canonical) run.tail (.done _)))
  obtain ⟨out, actualRun, same, allowed⟩ := pieces.relocate g.view_permissions g.agrees
    (fun image i hi => g.image_held image i (by omega))
  have serial := Crypto.BlsFpCanonical.RISCV64.StandardCall.result_of_schedule child run multiplication same
  have original := serial.bytes
  change (readLimbs out.mem (Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion actual).base).bytes =
    Crypto.BlsFpCanonical.referenceBytes (readLimbs g.view.mem (Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion actual).base).bytes at original
  rw [g.output_region, g.input_region, g.read_limbs _ g.input_valid g.input_held (by decide : 48 ≤ 48)] at original
  refine ⟨out, _, actualRun, ⟨original, serial.statusCode, serial.pc, serial.sp, serial.calleeSaved, serial.fixed, ?_⟩,
    a, b, d, run, by simp [List.append_assoc]⟩
  intro p outside
  exact actualRun.outside p (fun group found access here write => outside ((allowed group found access here).2.1 p write))

end Crypto.BlsFp2Sgn0.RISCV64
