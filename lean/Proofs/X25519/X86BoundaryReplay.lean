import Proofs.X25519.X86AffineReplay
import Proofs.X25519.X86PublicFrame
import Proofs.X25519.X86BoundaryResults

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X25519.Add.X86_64 (resultWords)
open Crypto.ChaCha20.X86_64 (execute)

private theorem address_equal {base : Val} {a b : Invocation base} (same : a.publiclyAgrees b) :
    InputAddresses a.cpu b.cpu ∧ a.cpu.regs.get .rdx = b.cpu.regs.get .rdx := by
  have h := same.1
  exact ⟨⟨(congrArg PublicBoundary.stackPointer h).symm, (congrArg PublicBoundary.scalarAddress h).symm,
    (congrArg PublicBoundary.coordinateAddress h).symm⟩, congrArg PublicBoundary.resultAddress h⟩

private theorem entered_addresses {base : Val} {a b : Invocation base}
    (same : InputAddresses a.cpu b.cpu) :
    InputAddresses (enter a.cpu) (enter b.cpu) := by
  have left : (enter a.cpu).regs = _ := (entry_frame _ a.live).1
  have right : (enter b.cpu).regs = _ := (entry_frame _ b.live).1
  unfold InputAddresses
  rw [left, right]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, same.1, same.2.1, same.2.2]

private theorem entered_pc {base : Val} (c : Invocation base) : (enter c.cpu).rip = base + 17#64 := by
  exact (entry_frame _ c.live).2.2.1.trans (congrArg (· + 17#64) c.entry)

structure BeforeOutput {base : Val} (call : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 1044#64
  stack : s.regs.get .rsp = call.cpu.regs.get .rsp - 568#64
  live : s.ms = none
  destination : s.regs.get .rbp = call.cpu.regs.get .rdx
  target : canonical (s.rip + 40#64) = true
  branch : zeroProbe (resultWords s) = 0#64 ↔
    sharedCoordinate (scalarWords call.cpu).bytes (coordinateWords call.cpu).bytes = 0

theorem Invocation.beforeOutput {base : Val} (c : Invocation base) {product : Cpu}
    (run : AffineBody base c.authority (enter c.cpu) product) :
    BeforeOutput c (reducedOutput product) := by
  obtain ⟨dst, sp, pos, _, live⟩ := reduced_output_frame product run.live
  have regs : (enter c.cpu).regs = _ := (entry_frame _ c.live).1
  have pc : (reducedOutput product).rip = base + 1044#64 := by
    rw [pos, run.pc, BitVec.add_assoc]
    rfl
  refine ⟨pc, ?_, live, ?_, ?_, ?_⟩
  · rw [sp, run.stack, regs, Regs.get_set_same]
  · rw [dst, run.destination, regs, Regs.get_set_ne _ _ _ _ (by decide)]
  · rw [pc, BitVec.add_assoc]
    exact (c.images.topRights.code 1084 (by decide +kernel)).1
  · have canonical := run.coordinate
    obtain ⟨hs, hu⟩ := c.enteredWords
    rw [hs, hu] at canonical
    rw [zeroProbe_eq_zero, canonical]

theorem BeforeOutput.epilogue {base : Val} {c : Invocation base} {s : Cpu}
    (ready : BeforeOutput c s) :
    (finishOutput s).rip = base + 1084#64 ∧
      (finishOutput s).regs.get .rsp = c.cpu.regs.get .rsp - 568#64 ∧ (finishOutput s).ms = none := by
  obtain ⟨_, _, stack, live, pc⟩ := finishOutput_effect s ready.live ready.target
  refine ⟨?_, stack.trans ready.stack, live⟩
  rw [pc, ready.pc, BitVec.add_assoc]
  rfl

private theorem outcome_observed_count (ops : List Instr) (s : Cpu) :
    (Crypto.X25519.Mul.X86_64.publicEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [Crypto.X25519.Mul.X86_64.publicEvents, List.length_cons, ih]

private theorem outcome_event_count (s : Cpu) : (outputEvents s).length ≤ 11 := by
  by_cases zero : (execute computeProbe s).flags.zf = true
  · simp only [outputEvents, if_pos zero, List.length_append, outcome_observed_count, List.length_cons, List.length_nil]
    decide +kernel
  · simp only [outputEvents, if_neg zero, List.length_append, outcome_observed_count, List.length_cons, List.length_nil]
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem boundary_paired {base : Val} (a b : Invocation base) (same : a.publiclyAgrees b) :
    ∃ left right events, NativeReplay base (scopeOf base a.cpu) a.authority a.cpu events left ∧
      NativeReplay base (scopeOf base b.cpu) b.authority b.cpu events right ∧ ScalarResult a left ∧ ScalarResult b right ∧ events.length ≤ 1400000 := by
  obtain ⟨productA, affineA, resultA⟩ := scalar_result a
  obtain ⟨productB, affineB, resultB⟩ := scalar_result b
  let rawA := reducedOutput productA
  let rawB := reducedOutput productB
  obtain ⟨sameAddresses, sameDst⟩ := address_equal same
  have entryA := a.native_prologue
  have entryB := b.native_prologue
  have prologueEq := prologue_public (a.entry.trans b.entry.symm) sameAddresses.1.symm a.live b.live
  have wordA := a.inputPath (entryA.keeps_code a.images.topRights a.images.top)
  have wordB := b.inputPath (entryB.keeps_code b.images.topRights b.images.top)
  have inputEq := input_events_agree ((entered_pc a).trans (entered_pc b).symm)
    (entered_addresses sameAddresses) (entry_frame _ a.live).2.2.2 (entry_frame _ b.live).2.2.2
  have leftStart := a.inputEntry.loop_start (entered_pc a) a.inputReady
  have rightStart := b.inputEntry.loop_start (entered_pc b) b.inputReady
  have stack : (afterInput (enter a.cpu)).regs.get .rsp = (afterInput (enter b.cpu)).regs.get .rsp := by
    rw [a.inputEntry.stack, b.inputEntry.stack]
    exact (entered_addresses sameAddresses).1.symm
  obtain ⟨_, mathA, mathB, mathCount⟩ := affineA.paired affineB leftStart rightStart stack a.imageScope b.imageScope
  have wholeA := entryA.append (wordA.append mathA)
  have wholeB := entryB.append (wordB.append mathB)
  have codeA := wholeA.keeps_code a.images.topRights a.images.top
  have codeB := wholeB.keeps_code b.images.topRights b.images.top
  have readyA : BeforeOutput a rawA := a.beforeOutput affineA
  have readyB : BeforeOutput b rawB := b.beforeOutput affineB
  have branch : zeroProbe (resultWords rawA) = 0#64 ↔ zeroProbe (resultWords rawB) = 0#64 :=
    readyA.branch.trans (same.zero_iff.trans readyB.branch.symm)
  have destination := readyA.destination.trans (sameDst.trans readyB.destination.symm)
  have outputEq := outcome_events_agree (readyA.pc.trans readyB.pc.symm) destination readyA.live readyB.live
    readyA.target readyB.target branch
  have writeA := native_output a readyA.pc readyA.live codeA readyA.destination readyA.target
  have writeB := native_output b readyB.pc readyB.live codeB readyB.destination readyB.target
  obtain ⟨pcA, stackA, liveA⟩ := readyA.epilogue
  obtain ⟨pcB, stackB, liveB⟩ := readyB.epilogue
  have returnA := native_epilogue a pcA liveA (writeA.keeps_code a.images.topRights codeA) stackA
  have returnB := native_epilogue b pcB liveB (writeB.keeps_code b.images.topRights codeB) stackB
  have resultSp := stackA.trans ((congrArg (· - 568#64) sameAddresses.1.symm).trans stackB.symm)
  have epilogueEq := epilogue_public (pcA.trans pcB.symm) resultSp liveA liveB
  refine ⟨_, _, _, wholeA.append (writeA.append returnA), ?_, resultA, resultB, ?_⟩
  · rw [prologueEq, inputEq, outputEq, epilogueEq]
    exact wholeB.append (writeB.append returnB)
  · simp only [List.length_append, straight_event_count, epilogueEvents]
    have inputs : saveFrame.length + inputCode.length + restoreFrame.length ≤ 200 := by decide +kernel
    have output := outcome_event_count rawA
    omega

end Crypto.X25519.Ladder.X86_64
