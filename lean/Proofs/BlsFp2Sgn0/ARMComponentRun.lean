import Proofs.BlsFpCanonical.ARMStandardEqual
import Proofs.BlsFp2Sgn0.ARMComponent
import Proofs.BlsFp2Sgn0.ARMPath
import Proofs.BlsFpCanonical.ARMResult
import Proofs.BlsFp2SignBit.ARMComponentRun

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp2SignBit.ARM64 (rebase child_cpu transport_abi keeps_outside)

variable {base : Word} {parent : Invocation base} {upper : Bool} {actual : State}

structure ComponentResult (g : ChildPoint parent upper actual) (out : State) : Prop where
  bytes : (readWords out.mem (scratch parent.cpu).base).bytes =
    Crypto.BlsFpCanonical.referenceBytes (readWords actual.mem (coefficient parent.cpu upper).base).bytes
  statusCode : out.readReg64 .x0 = 0#64
  returns : out.pc = actual.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI actual out
  frame : ∀ p, ¬(childScope base actual).exclusive p → out.mem.cells p = actual.mem.cells p
  permissions : ∀ p, out.mem.perm p = actual.mem.perm p

private theorem read_frame (r : Region) (valid : r.Valid) (len : r.bytes = 48) {m n : Arm64.Memory}
    (cells : ∀ p, r.Contains p → m.cells p = n.cells p) : readWords m r.base = readWords n r.base := by
  have word (off : Nat) (fits : off + 8 ≤ 48) :
      m.read64 (r.base + BitVec.ofNat 64 off) = n.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    apply cells
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by rw [len]; have lt := j.isLt; omega)
  have first := word 0 (by decide)
  simp only [BitVec.add_zero] at first
  have w8 : m.read64 (r.base + (8 : Word)) = n.read64 (r.base + (8 : Word)) := word 8 (by decide)
  have w16 : m.read64 (r.base + (16 : Word)) = n.read64 (r.base + (16 : Word)) := word 16 (by decide)
  have w24 : m.read64 (r.base + (24 : Word)) = n.read64 (r.base + (24 : Word)) := word 24 (by decide)
  have w32 : m.read64 (r.base + (32 : Word)) = n.read64 (r.base + (32 : Word)) := word 32 (by decide)
  have w40 : m.read64 (r.base + (40 : Word)) = n.read64 (r.base + (40 : Word)) := word 40 (by decide)
  unfold readWords
  rw [first, w8, w16, w24, w32, w40]

def childEvents (c : Crypto.BlsFpCanonical.ARM64.StandardCall.Invocation (canonicalBase base))
    (a b d : List InstructionObservation) :=
  a ++ [instructionObservation Crypto.BlsFpCanonical.ARM64.StandardCall.call (Crypto.BlsFpCanonical.ARM64.StandardCall.entered c.cpu)] ++ b ++ d

def ComponentTrace (g : ChildPoint parent upper actual) (events : List InstructionObservation) : Prop :=
  ∃ a b d, Crypto.BlsFpCanonical.ARM64.StandardCall.Path g.invocation a b d ∧ events = childEvents g.invocation a b d

theorem ComponentTrace.same_public {other : Invocation base} {s : State} {x y : List InstructionObservation}
    {g : ChildPoint parent upper actual} {h : ChildPoint other upper s}
    (same : Crypto.BlsFpCanonical.ARM64.StandardCall.SamePublic g.invocation h.invocation)
    (left : ComponentTrace g x) (right : ComponentTrace h y) : x = y := by
  obtain ⟨_, _, _, a, rfl⟩ := left
  obtain ⟨_, _, _, b, rfl⟩ := right
  exact Crypto.BlsFpCanonical.ARM64.StandardCall.public_trace same a b

theorem ComponentTrace.length_le {g : ChildPoint parent upper actual} {events : List InstructionObservation}
    (trace : ComponentTrace g events) : events.length ≤ 479 := by
  obtain ⟨_, b, _, run, rfl⟩ := trace
  simp only [childEvents, List.length_append, List.length_singleton, run.entry.event_count, (show b.length = Crypto.BlsFpMul.ARM64.stagedCode.length from run.multiply.event_count),
    run.tail.event_count]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
private theorem relocate (g : ChildPoint parent upper actual) {s : State} {events : List InstructionObservation}
    (path : LinkedExecution (Crypto.BlsFpCanonical.ARM64.StandardCall.imageAt (canonicalBase base)) g.view events s)
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result g.invocation s) :
    ∃ out, LinkedExecution (imageAt base) actual events out ∧ ComponentResult g out := by
  have entry := child_cpu (childScope base actual) actual
  obtain ⟨out, replay, cpu, cells⟩ := rebase path g.view_permissions entry g.borrow_agrees result.running
  refine ⟨out, lift_canonical replay, ⟨?_, (congrArg (fun s : State => s.readReg64 .x0) cpu).symm.trans result.statusCode, (congrArg State.pc cpu).symm.trans result.returns,
    (congrArg State.status cpu).symm.trans result.running, transport_abi result.abi entry cpu, ?_, replay.keeps_permissions⟩⟩
  · have outWords := read_frame _ g.slot_valid rfl (m := out.mem) (n := s.mem) (fun p held => by
      apply Eq.symm
      apply cells _ ∘ Or.inr ∘ Or.inr
      rwa [g.output_region])
    have inWords := read_frame _ g.coefficient_valid rfl (m := g.view.mem) (n := actual.mem) (fun p held => by
      have apart (slot : (Crypto.BlsFpCanonical.ARM64.StandardCall.outputRegion actual).Contains p) : False := by
        have stack := g.exclusive_inside p (.inr slot)
        exact parent.separated p (.inl stack) (.inr (.inr (.inr (.inr (g.coefficient_inside p held)))))
      apply g.borrow_agrees
      exact .inl (.inr (.inr (.inr ⟨g.input_region ▸ held, apart⟩))))
    have value := result.bytes
    change (readWords s.mem (Crypto.BlsFpCanonical.ARM64.StandardCall.outputRegion actual).base).bytes =
      Crypto.BlsFpCanonical.referenceBytes (readWords g.view.mem (Crypto.BlsFpCanonical.ARM64.StandardCall.inputRegion actual).base).bytes at value
    rw [g.output_region, g.input_region, inWords] at value
    rw [outWords]
    exact value
  · intro p outside
    exact keeps_outside replay p (fun e seen writes => outside ((path.borrowed_accesses g.view_permissions e seen).2.1 p writes))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem ChildPoint.native (g : ChildPoint parent upper actual) :
    ∃ out events, LinkedExecution (imageAt base) actual events out ∧ ComponentResult g out ∧ ComponentTrace g events := by
  let c := g.invocation
  have ready := Crypto.BlsFpCanonical.ARM64.StandardCall.call_ready c
  obtain ⟨w, memory, value, pc, childSP, live⟩ := ready.multiply
  have frame := Crypto.BlsFpCanonical.ARM64.StandardCall.return_frame ready w memory childSP
  obtain ⟨a, b, d, path⟩ := Crypto.BlsFpCanonical.ARM64.StandardCall.actual_path c ready pc live frame
  have result := Crypto.BlsFpCanonical.ARM64.StandardCall.serial_result ready w memory value live frame
  obtain ⟨out, replay, transported⟩ := relocate g path.linked result
  exact ⟨out, _, replay, transported, a, b, d, path, rfl⟩

end Crypto.BlsFp2Sgn0.ARM64
