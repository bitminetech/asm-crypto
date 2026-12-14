import Proofs.BlsFp12Frobenius.ARMProductStage

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_valid slice_inside)
open Crypto.BlsFp12Mul (whole)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay)

structure ReadyLane (base : Word) (initial s : Arm64.State) (i : Fin 6) : Prop where
  pointers : Pointers base initial s i.val
  pc : s.pc = base + 48#64
  live : s.status = .Running
  pref : Prefix (input initial) (output initial) (stack initial) initial.mem s.mem i.val

def addressedLane (s : Arm64.State) := runDecoded addresses s
def copiedLane (s : Arm64.State) := runDecoded copy (addressedLane s)
def negatePrepared (s : Arm64.State) := runDecoded readyNegate (copiedLane s)
def negateCalled (s : Arm64.State) := execute callNegate (negatePrepared s)

structure PrepareTrace (base : Word) (initial start out : Arm64.State) (i : Fin 6)
    (events : List InstructionObservation) : Prop where
  operandsReady : NegateReady base initial (negateCalled start) i
  indexed : Addressed base initial start (addressedLane start) i
  reads : IndexReads base start i
  copyRead : ∀ limb : Fin 6, (addressedLane start).mem.canRead
    (laneAddr (input initial) i + BitVec.ofNat 64 (8*limb.val)) 8 = true
  copyWrite : ∀ limb : Fin 6, (addressedLane start).mem.canWrite
    (scratch initial + BitVec.ofNat 64 (8*limb.val)) 8 = true
  copyPc : (copiedLane start).pc = base + 96#64
  copySp : (copiedLane start).sp = scratch initial
  callSite : (negatePrepared start).pc = base + 104#64
  callStack : (negatePrepared start).sp = scratch initial
  childStack : (negateCalled start).sp = scratch initial
  childLink : (negateCalled start).readReg64 .lr = base + 108#64
  replay : ∃ childEvents, Replay (Image.negate.program base) (negateCalled start) BlsFpNeg.ARM64.Standard.Actual.fullCode childEvents out ∧
    events = decodedEvents addresses start ++
    (decodedEvents copy (addressedLane start) ++
    (decodedEvents readyNegate (copiedLane start) ++
      (instructionObservation callNegate (negatePrepared start) :: childEvents)))

private theorem ready_stack {base : Word} (c : Invocation base) {s : Arm64.State} (sp : s.sp = scratch c.cpu) :
    s.spAligned = true := by
  unfold Arm64.State.spAligned
  rw [sp]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, c.workAligned]

attribute [local irreducible] runDecoded

set_option maxRecDepth 14000 in
set_option maxHeartbeats 9000000 in
theorem prepare_lane {base : Word} (c : Invocation base) {s : Arm64.State} (i : Fin 6)
    (ready : ReadyLane base c.cpu s i)
    {earlier : List InstructionObservation}
    (prior : LinkedExecution base c.cpu earlier s) :
    ∃ out events, LinkedExecution base s events out ∧ ScratchLane base c.cpu s out i ∧
      events.length = 15 + BlsFpNeg.ARM64.Standard.Actual.fullCode.length ∧ PrepareTrace base c.cpu s out i events := by
  let lane := laneAddr (input c.cpu) i
  let addressed := runDecoded addresses s
  let copied := runDecoded copy addressed
  let prepared := runDecoded readyNegate copied
  let called := execute callNegate prepared
  let out := runDecoded BlsFpNeg.ARM64.Standard.Actual.fullCode called
  have tables := Prefix.tables c ready.pref
  have indexReads := TablesStable.index_reads c tables prior.keeps_read i
  have indexed := addresses_effect ready.pointers ready.pc indexReads (ready_stack c ready.pointers.stack)
  have addrLive : addressed.status = .Running := indexed.live.trans ready.live
  obtain ⟨addressesObs, addressPath, addressLength, addressEventsExact⟩ := fragment_execution (f := .addresses) ready.pc
    (prior.loaded c.placed .wrapper) addrLive
  have seen := prior.append addressPath
  have srcValid : (fp2Region lane).Valid := lane_valid c.inputValid i
  have lowFit : (slice (fp2Region lane) 0 48).Valid :=
    slice_valid _ _ _ srcValid (by change 48 ≤ 96; decide) (by decide)
  have lower : (copiedRegion lane 6) = slice (fp2Region lane) 0 48 := by
    simp [copiedRegion, slice, fp2Region]
  have workLow : copiedRegion (scratch c.cpu) 6 = slice (work c.cpu) 0 48 := by
    rw [work_region]
    simp [copiedRegion, slice, fp2Region]
  have lowTarget : (copiedRegion addressed.sp 6).Valid := by
    rw [indexed.pointers.stack, workLow]
    exact slice_valid _ _ _ (work_valid c) (by change 48 ≤ 96; decide) (by decide)
  have apart : (copiedRegion addressed.sp 6).Disjoint (copiedRegion lane 6) := by
    rw [indexed.pointers.stack, workLow, lower]
    intro p both
    apply c.stackInput p
    refine ⟨work_inside c p ?_, lane_inside c.inputValid i p ?_⟩
    · exact slice_inside _ _ _ (work_valid c) (by change 48 ≤ 96; decide) (by decide) p both.1
    · exact slice_inside _ _ _ srcValid (by change 48 ≤ 96; decide) (by decide) p both.2
  have loanRead (limb : Fin 6) : addressed.mem.canRead (lane + BitVec.ofNat 64 (8*limb.val)) 8 = true := by
    apply seen.keeps_read
    apply caller_region_read _ (copiedRegion lane 6) (lower ▸ lowFit)
    · intro p held
      rw [lower] at held
      exact c.readInput p (lane_inside c.inputValid i p
        (slice_inside _ 0 48 srcValid (by change 48 ≤ 96; decide) (by decide) p held))
    · change 8*limb.val+8 ≤ 48
      have := limb.isLt
      omega
  have loanWrite (limb : Fin 6) : addressed.mem.canWrite (addressed.sp + BitVec.ofNat 64 (8*limb.val)) 8 = true := by
    apply seen.keeps_write
    apply caller_region_write _ (copiedRegion addressed.sp 6) lowTarget
    · intro p held
      rw [indexed.pointers.stack, workLow] at held
      exact c.writeStack p (work_inside c p (slice_inside _ 0 48 (work_valid c)
        (by change 48 ≤ 96; decide) (by decide) p held))
    · change 8*limb.val+8 ≤ 48
      have := limb.isLt
      omega
  have copiedFacts := copied_memory addressed lane indexed.temporary indexed.inputLane (lower ▸ lowFit) lowTarget apart
    loanRead loanWrite
  obtain ⟨copyMem0, copySource, copyPC0, copySP0, copyLive0⟩ := copiedFacts
  have copyMem : copied.mem = BlsFpNeg.ARM64.writeWords s.mem (scratch c.cpu) (readWords s.mem lane) := by
    rw [copyMem0, indexed.memory, indexed.pointers.stack]
  have copyPc : copied.pc = base + 96#64 := by rw [copyPC0, indexed.pc, BitVec.add_assoc]; rfl
  have copyLive : copied.status = .Running := copyLive0.trans addrLive
  have copySp : copied.sp = scratch c.cpu := copySP0.trans indexed.pointers.stack
  obtain ⟨copyObs, copyPath, copyLength, copyEventsExact⟩ := fragment_execution (f := .copy) indexed.pc
    (seen.loaded c.placed .wrapper) copyLive
  have seen := seen.append copyPath
  have prepFacts := prepareNegate_effect copied
  have prepPc : prepared.pc = base + 104#64 := by rw [prepFacts.2.2.2.1, copyPc, BitVec.add_assoc]; rfl
  have prepLive : prepared.status = .Running := prepFacts.2.2.2.2.1.trans copyLive
  obtain ⟨prepObs, prepPath, prepLength, prepEventsExact⟩ := fragment_execution (f := .prepareNegate) copyPc
    (seen.loaded c.placed .wrapper) prepLive
  have callPath : LinkedExecution base prepared [instructionObservation callNegate prepared] called :=
    fetched_call prepPc (by decide : 104 < 2^64) prepLive
      ((seen.append prepPath).loaded c.placed .wrapper) negate_site
  have seen := (seen.append prepPath).append callPath
  have callPc := negate_jump base prepared prepPc
  have callFacts := negate_arguments copied
  have copyStable : TablesStable base c.cpu.mem copied.mem := by
    intro table p held
    rw [copyMem]
    exact (work_lower_outside c _ _ p
      (fun hit => c.stackTable table p ⟨work_inside c p hit, held⟩)).trans (tables table p held)
  have readyNeg : NegateReady base c.cpu called i := {
    pc := callPc.1
    dst := callFacts.1.trans (congrArg (· + 48#64) copySp)
    src := callFacts.2.1.trans (congrArg (· + 48#64) copySource)
    read := fun p => seen.keeps_read p 1
    write := fun p => seen.keeps_write p 1
    modulus := by rw [show called.mem = copied.mem from callFacts.2.2.1]; exact TablesStable.negValue c copyStable
  }
  have sameLane : readFp2 copied.mem lane = readFp2 s.mem lane := by
    apply BlsFp6Neg.fp2_bytes_agree _ _ srcValid
    intro p held
    rw [copyMem]
    exact work_lower_outside c _ _ p (fun hit => c.stackInput p ⟨work_inside c p hit, lane_inside c.inputValid i p held⟩)
  have sourceHigh : readWords copied.mem (source copied + 48#64) = readWords s.mem (lane + 48#64) := by
    rw [copySource]
    exact congrArg BlsFp2Add.Coefficients.c1 sameLane
  have canonical : (readFp2 s.mem lane).canonical := by
    rw [ready.pref.future i (Nat.le_refl _)]
    exact c.canonical i
  have negOps := negate_args c i readyNeg
  have highValid : (readWords s.mem (lane + 48#64)).value < BlsFpNeg.modulus := canonical.2
  have conjugatedFacts := conjugated copied s.mem (readWords s.mem lane) (readWords s.mem (lane+48#64))
    (by rw [copyMem, copySp]) sourceHigh negOps highValid
  have beforeNegLive : called.status = .Running := callFacts.2.2.2.2.trans copyLive
  have negValid : (readWords called.mem (called.readReg64 .x0)).value < BlsFpNeg.modulus := by
    rw [show called.mem = copied.mem from callFacts.2.2.1, readyNeg.src]
    have high := congrArg BlsFp2Add.Coefficients.c1 sameLane
    change readWords copied.mem (lane + 48#64) = _ at high
    rw [high]; exact highValid
  obtain ⟨negObs, negatePath, negLength, negReplay⟩ := negation_replay callPc.1 beforeNegLive (seen.loaded c.placed .negate) negOps negValid
  have value : readFp2 out.mem (scratch c.cpu) =
      ⟨(readFp2 s.mem lane).c0, BlsFpNeg.negateWords (readFp2 s.mem lane).c1⟩ := by
    rw [← copySp]
    exact conjugatedFacts.2.1
  have keep (r : Fin 6) :
      out.readReg64 (.gpr (BitVec.ofNat 5 (19+r.val))) =
        addressed.readReg64 (.gpr (BitVec.ofNat 5 (19+r.val))) := by
    let id := BitVec.ofNat 5 (19+r.val)
    have saved : Crypto.AES128CTR.ARM64.nativeSaved id.toNat = true := by fin_cases r <;> decide +kernel
    have child := (BlsFpNeg.ARM64.Standard.Actual.frame called).regs id saved
    have copiedR := (copy_frame addressed).regs id (by simp [saved])
    have prepR := (prepare_negate_frame copied).regs id saved
    have call : called.readReg64 (.gpr id) = prepared.readReg64 (.gpr id) := by
      fin_cases r <;> simp (config := {decide := true}) [id, called, callNegate, Crypto.Poly1305.ARM64.call_state,
        Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
    exact child.trans (call.trans (prepR.trans copiedR))
  refine ⟨out, _, addressPath.append (copyPath.append (prepPath.append (callPath.append negatePath))), ?_, ?_, ?_⟩
  swap
  · simp only [List.length_append, List.length_cons, List.length_nil, addressLength, copyLength, prepLength, negLength]
    rfl
  · refine ⟨⟨(keep 0).trans indexed.pointers.result, (keep 1).trans indexed.pointers.operand,
      (keep 2).trans indexed.pointers.gamma, (keep 3).trans indexed.pointers.counter,
      conjugatedFacts.2.2.2.1.trans copySp⟩,
      (keep 4).trans indexed.laneOffset, (keep 5).trans indexed.powerIndex,
      conjugatedFacts.2.2.1.trans callPc.2, conjugatedFacts.2.2.2.2.trans copyLive, value, canonical, ?_⟩
    intro p away
    have memOut : out.mem = _ := conjugatedFacts.1
    rw [memOut, copySp]
    exact (work_upper_outside c _ _ p away).trans (work_lower_outside c _ _ p away)
  · refine ⟨readyNeg, indexed, indexReads, loanRead, ?_, copyPc, copySp, prepPc,
      prepFacts.2.2.2.2.2.trans copySp, callFacts.2.2.2.1.trans copySp, callPc.2, negObs, negReplay, ?_⟩
    · intro limb
      rw [← indexed.pointers.stack]
      exact loanWrite limb
    · rw [addressEventsExact, copyEventsExact, prepEventsExact]
      rfl


end Crypto.BlsFp12Frobenius.ARM64
