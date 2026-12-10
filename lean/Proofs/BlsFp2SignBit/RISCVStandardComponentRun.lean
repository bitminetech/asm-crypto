import Proofs.BlsFp2SignBit.RISCVStandardComponent
import Proofs.BlsFpSignBit.RISCVStandardEqual

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU Reg BorrowAgreement memoryEvent)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (savedReg permission_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)

variable {base : Addr} {c : Invocation base} {upper : Bool} {actual : CPU}

inductive ScopedRun (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | done (s : CPU) : ScopedRun base s [] s
  | part {s t u : CPU} {image : ChildImage} {ops : List Op} {head tail : List (List Access)}
      (step : Replay image.bytes (image.address (signBase base)) s ops head t)
      (rest : ScopedRun base t tail u) : ScopedRun base s (head ++ tail) u

private theorem ScopedRun.relocate {s t other : CPU} {events : List (List Access)} {footprint : BorrowScope}
    (run : ScopedRun base s events t) (permissions : ScopedPermissions footprint s.mem)
    (initial : BorrowAgreement footprint.protected s other)
    (holds : ∀ (image : ChildImage) i, i < byteLength image.bytes →
      footprint.protected (image.address (signBase base) + BitVec.ofNat 64 i)) :
    ∃ out, LinkedRun base other events out ∧ BorrowAgreement footprint.protected t out ∧ Allowed footprint events := by
  induction run generalizing other with
  | done => exact ⟨_, .done _, initial, by simp [Allowed]⟩
  | @part s t u image ops head tail step _ ih =>
    obtain ⟨mid, proof, same⟩ := rebase step permissions initial (holds image)
    obtain ⟨out, finish, facts, allowed⟩ := ih (permission_frame step permissions) same
    refine ⟨out, .segment (image := .sign image) proof finish, facts, ?_⟩
    intro e present
    rcases List.mem_append.mp present with before | after
    · exact step.borrowed_accesses permissions _ before
    · exact allowed _ after

structure ComponentResult (g : ChildPoint c upper actual) (out : CPU) : Prop where
  word : out.mem.read64 (componentOutput c.cpu upper).base =
    Crypto.BlsFpSignBit.reference (readLimbs actual.mem (coefficient c.cpu upper).base).bytes
  returns : out.pc = actual.reg 1#5
  stack : out.reg 2#5 = actual.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = actual.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = actual.reg r
  frame : ∀ p, ¬(childScope base actual).exclusive p → out.mem.cells p = actual.mem.cells p

def ComponentTrace (g : ChildPoint c upper actual) (seen : List (List Access)) : Prop :=
  ∃ a b m d e, Crypto.BlsFpSignBit.RISCV64.StandardCall.Path g.invocation a b m d e ∧
    seen = Crypto.BlsFpSignBit.RISCV64.StandardCall.events a b m d e

theorem ComponentTrace.same_public {other : Invocation base} {right : CPU} {x y : List (List Access)}
    {g : ChildPoint c upper actual} {h : ChildPoint other upper right}
    (same : Crypto.BlsFpSignBit.RISCV64.StandardCall.SamePublic g.invocation h.invocation)
    (a : ComponentTrace g x) (b : ComponentTrace h y) : x = y := by
  obtain ⟨_, _, _, _, _, left, rfl⟩ := a
  obtain ⟨_, _, _, _, _, right, rfl⟩ := b
  exact Crypto.BlsFpSignBit.RISCV64.StandardCall.public_trace same left right

theorem ComponentTrace.length_le {g : ChildPoint c upper actual} {seen : List (List Access)}
    (trace : ComponentTrace g seen) : seen.length ≤ Crypto.BlsFpSignBit.RISCV64.StandardCall.stepBound := by
  obtain ⟨_, _, _, _, _, path, rfl⟩ := trace
  simp only [Crypto.BlsFpSignBit.RISCV64.StandardCall.events, List.length_append, path.start.event_count,
    path.child.wrapper.event_count, path.child.inner.event_count, path.child.tail.event_count,
    path.exit.event_count, Crypto.BlsFpSignBit.RISCV64.StandardCall.stepBound, Crypto.BlsFpCanonical.RISCV64.StandardCall.stepBound,
    Nat.add_assoc, Nat.le_refl]

attribute [local irreducible] Crypto.BlsFpSignBit.RISCV64.StandardCall.finished

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem ChildPoint.native (g : ChildPoint c upper actual) :
    ∃ out seen, LinkedRun base actual seen out ∧ ComponentResult g out ∧ ComponentTrace g seen := by
  let child := g.invocation
  obtain ⟨a, b, m, d, e, run⟩ := child.native_path
  let finish := Crypto.BlsFpSignBit.RISCV64.StandardCall.finished child
  have pieces : ScopedRun base child.cpu (a ++ (b ++ (m ++ (d ++ e)))) finish := by
    refine .part (image := .wrapper) run.start (.part (image := .child .canonical) run.child.wrapper
      (.part (image := .child .multiply) run.child.inner (.part (image := .child .canonical) run.child.tail ?_)))
    rw [← List.append_nil e]
    exact .part (image := .wrapper) run.exit (.done _)
  obtain ⟨out, actualRun, same, allowed⟩ := pieces.relocate g.view_permissions g.agrees
    (fun image i hi => g.image_held image i (by omega))
  obtain ⟨_, product⟩ := run.product
  have serial := child.return_facts product run.result
  have original := child.signed_word product run.result
  have reg (r : Reg) : out.reg r = finish.reg r := by simp only [CPU.reg, same.registers]
  have output : out.mem.read64 (componentOutput c.cpu upper).base = finish.mem.read64 (componentOutput c.cpu upper).base := by
    apply read64_eq_of_cells
    intro i
    apply Eq.symm
    apply same.memory
    apply Or.inr ∘ Or.inl
    rw [g.output_region]
    exact caller_region_contains_offset _ g.slot_valid _ i.isLt
  change finish.mem.read64 (Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion actual).base =
    Crypto.BlsFpSignBit.reference (readLimbs g.view.mem (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion actual).base).bytes at original
  rw [g.output_region, g.input_region, g.read_limbs _ g.input_valid g.input_held (by decide : 48 ≤ 48)] at original
  have exactTrace : Crypto.BlsFpSignBit.RISCV64.StandardCall.events a b m d e = a ++ (b ++ (m ++ (d ++ e))) := by
    simp [Crypto.BlsFpSignBit.RISCV64.StandardCall.events, List.append_assoc]
  refine ⟨out, _, actualRun, ⟨output.trans original, same.pc.symm.trans serial.pc, (reg _).trans serial.sp,
    fun i => (reg _).trans (serial.saved i), fun r h => (reg _).trans (run.fixed r h), ?_⟩,
    a, b, m, d, e, run, exactTrace.symm⟩
  intro p outside
  exact actualRun.outside p (fun group found access here write => outside ((allowed group found access here).2.1 p write))

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
