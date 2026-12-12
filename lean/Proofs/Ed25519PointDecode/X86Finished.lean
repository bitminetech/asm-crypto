import Proofs.Ed25519PointDecode.X86EntryTrace
import Proofs.Ed25519PointDecode.X86Output
import Proofs.Ed25519PointDecode.X86Initialize

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)
open Crypto.Ed25519.PointEncode.ARM64 (slice_valid slice_inside)
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding)

def decoderResult (s : Cpu) : Option Encoding :=
  if PointEncode.prime ≤ canonicalInteger s % 2^255 then none
  else (RISCV64.selectedRoot (originalOrdinate s)).bind fun (_, raw) => signCalls (originalSign s) (freeze raw)

def expectedStatus : Option Encoding → Val
  | none => 5#64
  | some _ => 0#64

structure Finished {base : Val} (c : Caller base) (s out : Cpu) (events : List Event)
    (result : Option Encoding) : Prop where
  path : NativePath base c.clipped s events out
  live : out.ms = none
  pc : out.rip = SavedLink c.cpu
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  status : out.regs.get .rax = expectedStatus result
  frame : ∀ p, ¬(storage c.cpu).Contains p → (result.isNone ∨ ¬(callerOutput c.cpu).Contains p) →
    out.mem.read p = s.mem.read p
  output : ∀ x, result = some x →
      fieldAt out (c.cpu.regs.get .rsi) = x ∧
      fieldAt out (c.cpu.regs.get .rsi + 32#64) = originalOrdinate c.cpu ∧
      fieldAt out (c.cpu.regs.get .rsi + 64#64) = PointDecode.one ∧
      fieldAt out (c.cpu.regs.get .rsi + 96#64) = mul x (originalOrdinate c.cpu)

def finishParts (result : Option Encoding) : List Part :=
  match result with
  | none => [.control .reject, .control .returnToCaller]
  | some _ => [.control .output, .field ⟨22, by decide⟩ false, .control .success, .control .returnToCaller]

theorem finishReject {base : Val} {c : Caller base} {s : Cpu} (place : Placement base c s)
    (frame : ReturnFrame c s) (pc : s.rip = base + 1031#64) :
    ∃ out events, Finished c s out events none ∧ events.length ≤ 10 ∧ PublicTrace c (finishParts none) events := by
  obtain ⟨advance, memory, live, status, regs⟩ := rejectStatus_effect s place.live
  obtain ⟨first, mark, marked, observed⟩ := ControlFragment.runBody .reject (by decide) place pc live
  let t := run rejectStatus s
  have place' : Placement base c t := place.follow mark (regs _ (by decide)) (regs _ (by decide)) live
  have pc' : t.rip = base + 1035#64 := by rw [show t.rip = _ from advance, pc, BitVec.add_assoc]; rfl
  obtain ⟨out, last, returned⟩ := returnDecoder place' (frame.kept (fun p _ => congrArg (·.read p) memory)) pc'
  refine ⟨out, first ++ last, ⟨mark.append returned.path, returned.live, returned.pc, returned.stack, returned.saved,
    returned.status.trans status, fun p _ _ => congrArg (·.read p) (returned.memory.trans memory), by simp⟩, ?_, ?_⟩
  · rw [List.length_append, marked, returned.count]
    decide +kernel
  · exact (PublicTrace.single (.controlObserved .reject place pc live observed)).append returned.observed

attribute [local irreducible] Mem.readSize X86.run fieldAt in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem finishSuccess {base : Val} {c : Caller base} {s : Cpu} {x : Encoding}
    (place : Placement base c s) (frame : ReturnFrame c s) (pc : s.rip = base + 907#64)
    (xBytes : slotValue c s (.local 96) = x)
    (yBytes : slotValue c s (.local 0) = originalOrdinate c.cpu)
    (bounded : ofLE (slotValue c s (.literal exponentOffset)) < 2^255) :
    ∃ out events, Finished c s out events (some x) ∧ events.length ≤ (childInstructionBound + 8) + 30 ∧
      PublicTrace c (finishParts (some x)) events := by
  obtain ⟨coords, seen, wrote⟩ := writeCoordinates place pc xBytes yBytes bounded
  let i : Fin fieldStages.size := ⟨22, by decide⟩
  obtain ⟨t, child, stage⟩ := executeStage i wrote.place wrote.pc false
    (by intro bad; change 22 = 19 at bad; omega) wrote.bounded
  have coordsFrame := frame.kept (fun p hit => wrote.frame p (ReturnFrame.outsideOutput c p hit))
  have preserveReturn := coordsFrame.kept (fun p hit =>
    stage.keepsProtected (ReturnFrame.outsideWork c p hit) (fun _ => ReturnFrame.outsideOutput c p hit))
  have target : canonical (t.rip + 8#64) = true := by
    rw [show t.rip = base + 1027#64 from stage.pc, BitVec.add_assoc]
    exact c.canonicalDecoder 1035 (by decide +kernel)
  obtain ⟨advance, mem, live, status, regs⟩ := success_effect t stage.placement.live target
  obtain ⟨mark, marks, marked, observed⟩ := ControlFragment.runBody .success (by decide) stage.placement stage.pc live
  let q := run success t
  have place' : Placement base c q := stage.placement.follow marks (regs _ (by decide)) (regs _ (by decide)) live
  have pc' : q.rip = base + 1035#64 := by rw [show q.rip = _ from advance, show t.rip = base + 1027#64 from stage.pc, BitVec.add_assoc]; rfl
  obtain ⟨out, last, ret⟩ := returnDecoder place' (preserveReturn.kept (fun p _ => congrArg (·.read p) mem)) pc'
  have atT := stage.value
  change fieldAt t (c.cpu.regs.get .rsi + 96#64) = mul (slotValue c coords (.local 96)) (slotValue c coords (.local 0)) at atT
  rw [wrote.xLocal, wrote.yLocal] at atT
  have keepsCoords (off : Nat) (fits : off + 32 ≤ 128) (apart : off + 32 ≤ 96) :
      fieldAt t (outputRange c off).base = fieldAt coords (outputRange c off).base := by
    have h := outputRange_valid c off fits
    unfold fieldAt
    apply congrArg Words.bytes
    apply memoryWordsAgrees _ _ _ (show (Crypto.X25519.Add.fieldRegion (outputRange c off).base).Valid from h)
    intro p hit
    apply stage.frame p
    · intro hit'
      exact outputRange_apart c off 96 (by decide) apart p ⟨hit, hit'⟩
    · intro w
      apply c.stackOutput p
      exact ⟨slice_inside c.storageValid (by decide : 0 + 240 ≤ 648) (by decide) p w,
        outputRange_inside c fits p hit⟩
  have keepMem : out.mem = t.mem := ret.memory.trans mem
  have keepAt (p : Val) : fieldAt out p = fieldAt t p := by unfold fieldAt memoryWords; rw [keepMem]
  refine ⟨out, _, ⟨((wrote.path.append stage.path).append marks).append ret.path,
    ret.live, ret.pc, ret.stack, ret.saved, ret.status.trans status, ?_, ?_⟩, ?_, ?_⟩
  · intro p outside h
    have outRegion : ¬(callerOutput c.cpu).Contains p := h.resolve_left (by simp)
    rw [keepMem]
    exact (stage.keepsProtected (fun w => outside (slice_inside c.storageValid
      (by decide : 0 + 592 ≤ 648) (by decide) p w)) (fun _ => outRegion)).trans (wrote.frame p outRegion)
  · intro y same
    cases same
    have xSame := keepsCoords 0 (by decide) (by decide)
    have ySame := keepsCoords 32 (by decide) (by decide)
    have zSame := keepsCoords 64 (by decide) (by decide)
    simp only [outputRange_base, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at xSame ySame zSame
    exact ⟨(keepAt _).trans (xSame.trans wrote.xBytes), (keepAt _).trans (ySame.trans wrote.yBytes),
      (keepAt _).trans (zSame.trans wrote.zBytes), (keepAt _).trans atT⟩

  · have fit := stage.bound
    change mark.length = 2 at marked
    simp only [List.length_append, wrote.count, marked, ret.count]
    omega
  · have childTrace := PublicTrace.single (PublicPart.fixedField i (by decide) wrote.pc stage)
    have markedTrace := PublicTrace.single (PublicPart.controlObserved .success stage.placement stage.pc live observed)
    exact ((wrote.observed.append childTrace).append markedTrace).append ret.observed

def instructionBound : Nat := 23 * (childInstructionBound + 8) + 128

theorem Finished.prepend {base : Val} {c : Caller base} {s t out : Cpu} {a b : List Event}
    {result : Option Encoding} (after : Finished c t out b result)
    (before : NativePath base c.clipped s a t)
    (frame : ∀ p, ¬(storage c.cpu).Contains p → t.mem.read p = s.mem.read p) :
    Finished c s out (a ++ b) result :=
  ⟨before.append after.path, after.live, after.pc, after.stack, after.saved, after.status,
    fun p outside h => (after.frame p outside h).trans (frame p outside), after.output⟩

private theorem outsideWork {base : Val} {c : Caller base} {p : Val}
    (h : ¬(storage c.cpu).Contains p) : ¬(workSlice c 0 592).Contains p :=
  fun hit => h (slice_inside c.storageValid (by decide : 0 + 592 ≤ 648) (by decide) p hit)

def afterRootParts (y : Encoding) (bit : Nat) (root : Option (Bool × Encoding)) : List Part :=
  match root with
  | none => rootTestParts y ++ finishParts none
  | some (corrected, raw) =>
    (rootTestParts y ++ correctionParts corrected ++ [.field ⟨19, by decide⟩ corrected]) ++
      signParts bit (freeze raw) ++ finishParts (signCalls bit (freeze raw))

def afterPrefixParts (s : Cpu) : List Part :=
  afterRootParts (originalOrdinate s) (originalSign s) (RISCV64.selectedRoot (originalOrdinate s))

set_option maxRecDepth 16000 in
attribute [local irreducible] RISCV64.selectedRoot freeze signCalls rootTestParts signParts in
private theorem prefixMiss (s : Cpu) (choice : RISCV64.selectedRoot (originalOrdinate s) = none) :
    afterPrefixParts s = rootTestParts (originalOrdinate s) ++ finishParts none := by
  exact congrArg (afterRootParts (originalOrdinate s) (originalSign s)) choice

set_option maxRecDepth 16000 in
attribute [local irreducible] RISCV64.selectedRoot freeze signCalls rootTestParts signParts in
private theorem prefixHit (s : Cpu) {corrected : Bool} {raw : Encoding} {result : Option Encoding}
    (choice : RISCV64.selectedRoot (originalOrdinate s) = some (corrected, raw))
    (signedChoice : signCalls (originalSign s) (freeze raw) = result) :
    afterPrefixParts s =
      (rootTestParts (originalOrdinate s) ++ correctionParts corrected ++ [.field ⟨19, by decide⟩ corrected]) ++
        signParts (originalSign s) (freeze raw) ++ finishParts result := by
  calc
    _ = afterRootParts (originalOrdinate s) (originalSign s) (some (corrected, raw)) :=
      congrArg (afterRootParts (originalOrdinate s) (originalSign s)) choice
    _ = _ := congrArg (fun outcome =>
      (rootTestParts (originalOrdinate s) ++ correctionParts corrected ++ [.field ⟨19, by decide⟩ corrected]) ++
        signParts (originalSign s) (freeze raw) ++ finishParts outcome) signedChoice

inductive DecoderObservations {base : Val} (c : Caller base) : List Event → Prop where
  | rejectedRange {entry tail : List Event} (front : Ready c entry)
      (invalid : PointEncode.prime ≤ canonicalInteger c.cpu % 2^255)
      (finish : PublicTrace c (finishParts none) tail) :
      DecoderObservations c (entry ++ tail)
  | canonical {entry initial calls body : List Event} {terminal : Cpu} (front : Ready c entry)
      (valid : ¬PointEncode.prime ≤ canonicalInteger c.cpu % 2^255)
      (init : PublicTrace c [.control .init] initial) (early : PrefixTrace c 18 terminal calls)
      (tail : PublicTrace c (afterPrefixParts c.cpu) body) :
      DecoderObservations c (((entry ++ initial) ++ calls) ++ body)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem DecoderObservations.paired {base : Val} {c d : Caller base} {a b : List Event}
    (left : DecoderObservations c a) (right : DecoderObservations d b) (same : SamePublic c d) :
    a = b := by
  have bytes : canonicalInteger c.cpu = canonicalInteger d.cpu := by
    rw [← inputBytes_integer, ← inputBytes_integer, same.encoding]
  have parts : afterPrefixParts c.cpu = afterPrefixParts d.cpu := by
    exact congrArg (fun n =>
      let y := EthLib.Base.ByteOrder.toLE 32 (n % 2^255)
      afterRootParts y (n / 2^255) (RISCV64.selectedRoot y)) bytes
  cases left with
  | rejectedRange front invalid finish =>
    cases right with
    | rejectedRange front' invalid' finish' =>
      rw [front.paired front' same, finish.paired finish' same.stack same.outputAddress]
    | canonical front' valid' init' early' tail' =>
      exact False.elim (valid' (bytes ▸ invalid))
  | canonical front valid init early tail =>
    cases right with
    | rejectedRange front' invalid' finish' =>
      exact False.elim (valid (bytes.symm ▸ invalid'))
    | canonical front' valid' init' early' tail' =>
      rw [front.paired front' same, init.paired init' same.stack same.outputAddress,
        early.paired early' same.stack same.outputAddress,
        tail.paired (parts.symm ▸ tail') same.stack same.outputAddress]

set_option maxRecDepth 16000 in
attribute [local irreducible] Mem.readSize X86.run slotValue signCalls freeze mul RISCV64.selectedRoot afterPrefixParts rootTestParts signParts in
set_option maxHeartbeats 3600000 in
theorem Caller.nativeDecode {base : Val} (c : Caller base)
    (literal : ∀ off, (Slot.literal off).Valid → slotValue c c.cpu (.literal off) = literalValue off) :
    ∃ out events, Finished c c.cpu out events (decoderResult c.cpu) ∧ events.length ≤ instructionBound ∧
      DecoderObservations c events := by
  obtain ⟨front, pre⟩ := c.ready
  unfold decoderResult
  by_cases fail : PointEncode.prime ≤ canonicalInteger c.cpu % 2^255
  · rw [if_pos fail]
    obtain ⟨out, seen, ret, count, finish⟩ := finishReject pre.placement pre.frame (by simpa only [if_pos fail] using pre.pc)
    refine ⟨out, _, ret.prepend pre.path pre.memory, ?_, .rejectedRange pre fail finish⟩
    have frontCount := pre.bound
    rw [List.length_append]
    unfold instructionBound
    omega
  rw [if_neg fail]
  obtain ⟨init, setup⟩ := c.initialize pre (by simpa only [if_neg fail] using pre.pc) literal
  have exp := setup.values.holds (.literal exponentOffset) (.literal exponentOffset (by decide))
  obtain ⟨candidate, calls, ran⟩ := runPrefix setup.state 18 (by decide) exp
  have frontPath := (pre.path.append setup.path).append ran.path
  have original (p : Val) (outside : ¬(storage c.cpu).Contains p) :
      candidate.mem.read p = c.cpu.mem.read p := (ran.frame p (outsideWork outside)).trans
    ((setup.frame p outside).trans (pre.memory p outside))
  have frame : ReturnFrame c candidate :=
    (pre.frame.kept (fun p h => setup.kept p (ReturnFrame.outsideWork c p h))).kept
      (fun p h => ran.frame p (ReturnFrame.outsideWork c p h))
  have values := ran.state.candidate setup.values
  cases roots : RISCV64.selectedRoot (originalOrdinate c.cpu) with
  | none =>
    obtain ⟨tested, tests, branch⟩ := rootComparisons ran.state.placement ran.state.pc values
    have pc : tested.rip = base + 1031#64 := by simpa only [roots] using branch.resume
    obtain ⟨out, seen, ret, count, finish⟩ := finishReject branch.place
      (frame.kept (fun p _ => congrArg (·.read p) branch.unchanged)) pc
    refine ⟨out, _, (ret.prepend branch.replay (fun p _ => congrArg (·.read p) branch.unchanged)).prepend frontPath original, ?_, ?_⟩
    · have frontCount := pre.bound
      have callsCount := ran.bound
      have testsCount := branch.bound
      simp only [List.length_append, setup.count, instructionBound]
      omega
    · have body : @PublicTrace base c (afterPrefixParts c.cpu) (tests ++ seen) := by
        rw [prefixMiss c.cpu roots]
        exact branch.observed.append finish
      exact .canonical pre fail setup.observed ran.trace body
  | some proposed =>
    obtain ⟨corrected, raw⟩ := proposed
    obtain ⟨root, checking, got⟩ := rootAfterTests ran.state setup.values roots
    have exp' : ofLE (slotValue c root (.literal exponentOffset)) < 2^255 := by
      rw [got.held _ (by decide) rfl (by intro h; cases h) (by intro h; cases h),
        ran.state.values _ (by decide) rfl, prefixLiteral, exp]
      change ofLE (literalValue exponentOffset) < 2^255
      decide +kernel
    have sign : (root.regs.get .rbp).toNat = originalSign c.cpu := by
      rw [got.sign, show candidate.regs.get .rbp = _ from ran.saved ⟨1, by decide⟩,
        show (initState (readyState c.cpu)).regs = _ from setup.regs]
      exact pre.sign
    obtain ⟨signed, handling, gotSign⟩ := runSign got.placement got.pc got.rootValue
      ((got.held (.local 0) (by decide) rfl (by decide) (by decide)).trans values.yBytes)
      ((got.held (.local 288) (by decide) rfl (by decide) (by decide)).trans values.zero)
      exp' sign (originalSign_binary c.cpu)
    have frame' := (frame.kept (fun p h => got.memory p (ReturnFrame.outsideWork c p h))).kept
      (fun p h => gotSign.memory p (ReturnFrame.outsideWork c p h))
    have frontPath' := (frontPath.append got.path).append gotSign.path
    have original' (p : Val) (outside : ¬(storage c.cpu).Contains p) :
        signed.mem.read p = c.cpu.mem.read p := (gotSign.memory p (outsideWork outside)).trans
      ((got.memory p (outsideWork outside)).trans (original p outside))
    have frontCount := pre.bound
    have callsCount := ran.bound
    have rootsCount := got.bound
    have signCount := gotSign.bound
    change ∃ out events, Finished c c.cpu out events (signCalls (originalSign c.cpu) (freeze raw)) ∧
      events.length ≤ instructionBound ∧ DecoderObservations c events
    cases signedRoot : signCalls (originalSign c.cpu) (freeze raw) with
    | none =>
      have pc : signed.rip = base + 1031#64 := by simpa only [signedRoot] using gotSign.pc
      obtain ⟨out, seen, ret, count, finish⟩ := finishReject gotSign.placement frame' pc
      refine ⟨out, _, ret.prepend frontPath' original', ?_, ?_⟩
      · simp only [List.length_append, setup.count, instructionBound]
        omega
      · have body : @PublicTrace base c (afterPrefixParts c.cpu) ((checking ++ handling) ++ seen) := by
          rw [prefixHit c.cpu roots signedRoot]
          exact (got.observed.append gotSign.observed).append finish
        simpa only [List.append_assoc] using DecoderObservations.canonical pre fail setup.observed ran.trace body
    | some x =>
      have whereAt : signed.rip = base + 907#64 ∧ slotValue c signed (.local 96) = x := by
        simpa only [signedRoot] using gotSign.pc
      have bounded : ofLE (slotValue c signed (.literal exponentOffset)) < 2^255 := by
        have kept : slotValue c signed (.literal exponentOffset) = slotValue c root (.literal exponentOffset) := by
          unfold slotValue fieldAt
          apply congrArg Words.bytes
          apply memoryWordsAgrees _ _ _
            (((Slot.literal exponentOffset).field c).symm ▸ Slot.extent c (.literal exponentOffset) (by decide))
          intro p hit
          apply gotSign.memory p
          apply outsideWork
          intro stack
          exact c.stackSeparate p stack (.inl (Slot.contains c (.literal exponentOffset) (by decide)
            ((Slot.literal exponentOffset).field c ▸ hit)))
        rwa [kept]
      obtain ⟨out, seen, ret, count, finish⟩ := finishSuccess gotSign.placement frame' whereAt.1 whereAt.2 gotSign.ordinate bounded
      refine ⟨out, _, ret.prepend frontPath' original', ?_, ?_⟩
      · simp only [List.length_append, setup.count, instructionBound]
        omega
      · have body : @PublicTrace base c (afterPrefixParts c.cpu) ((checking ++ handling) ++ seen) := by
          rw [prefixHit c.cpu roots signedRoot]
          exact (got.observed.append gotSign.observed).append finish
        simpa only [List.append_assoc] using DecoderObservations.canonical pre fail setup.observed ran.trace body

end Crypto.Ed25519.PointDecode.X86_64
