import Proofs.BlsFp12Frobenius.X86StageBase

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp6Neg (fp2Region readFp2 fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_valid slice_inside words_agree)
open Crypto.BlsFpNeg (negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFp2Add.ARM64 (original_words lowOutside words_from_read)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsFpNeg.X86_64 (clobbers)

structure ReadyLane (base : Val) (initial s : Cpu) (i : Fin 6) : Prop where
  pointers : Pointers base initial s i.val
  pc : s.rip = base + 30#64
  live : s.ms = none
  pref : Prefix (input initial) (output initial) (stack initial) (byteView initial.mem) (byteView s.mem) i.val

structure ScratchLane (base : Val) (initial before s : Cpu) (i : Fin 6) : Prop where
  pointers : Pointers base initial s i.val
  offset : s.regs.get .r14 = BitVec.ofNat 64 (96*i.val)
  degree : s.regs.get .r15 = BitVec.ofNat 64 (Crypto.BlsFp12Frobenius.degree i).val
  pc : s.rip = base + 159#64
  live : s.ms = none
  value : let lane := readFp2 (byteView before.mem) (laneAddr (input initial) i)
    readFp2 (byteView s.mem) (scratch initial) = ⟨lane.c0, negateWords lane.c1⟩
  canonical : (readFp2 (byteView before.mem) (laneAddr (input initial) i)).canonical
  frame : ∀ p, ¬(temporary initial).Contains p → ¬(child initial).Contains p →
    (byteView s.mem).cells p = (byteView before.mem).cells p

def addressedState (s : Cpu) := execute addresses s
def lowCopied (s : Cpu) := execute copy (addressedState s)
def negatePrepared (s : Cpu) := execute readyNegate (lowCopied s)
def negateCalled (base : Val) (s : Cpu) := callState (negatePrepared s) (negateSite base) (base + 159#64)

def prepareSteps : Nat := 33 + BlsFpNeg.X86_64.Standard.fullCode.length

structure PrepareTrace (base : Val) (c : Invocation base) (start out : Cpu) (i : Fin 6) (events : List Event) : Prop where
  located : Addressed base c.cpu start (addressedState start) i
  negation : NegateReady base c.cpu (negateCalled base start) i c.authority
  inputFit : (copiedRegion (src (addressedState start)) 6).Valid
  outputFit : (copiedRegion (dst (addressedState start)) 6).Valid
  copyApart : (copiedRegion (dst (addressedState start)) 6).Disjoint (copiedRegion (src (addressedState start)) 6)
  copyPc : (lowCopied start).rip = base + 144#64
  copySp : (lowCopied start).regs.get .rsp = scratch c.cpu
  prepPc : (negatePrepared start).rip = base + 154#64
  prepSp : (negatePrepared start).regs.get .rsp = scratch c.cpu
  replay : ∃ negEvents,
    BlsFpNeg.X86_64.Standard.ActualRules.Replay BlsFpNeg.StandardImage.x86Instructions (negateSite base) c.authority
      (negateCalled base start) BlsFpNeg.X86_64.Standard.fullCode negEvents out ∧
    events = observeOps addresses start ++ (observeOps copy (addressedState start) ++
      (observeOps readyNegate (lowCopied start) ++ (Callee.negate.event (negatePrepared start) :: negEvents)))

private theorem prepare_register (s : Cpu) (live : s.ms = none) (r : GPR) (ri : r ≠ .rdi ∧ r ≠ .rsi) :
    (execute readyNegate s).regs.get r = s.regs.get r := by
  simp only [readyNegate, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl, step_lea _ _ _ (by exact live) rfl]
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm ri.2), Regs.get_set_ne _ _ _ _ (Ne.symm ri.1)]

attribute [local irreducible] execute

set_option maxRecDepth 22000 in
set_option maxHeartbeats 10000000 in
theorem prepare_lane {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 6) (ready : ReadyLane base c.cpu s i)
    {older : List Event} (prior : Path base c.authority c.cpu older s) :
    ∃ out events, Path base c.authority s events out ∧ ScratchLane base c.cpu s out i ∧
      events.length = prepareSteps ∧ PrepareTrace base c s out i events := by
  let lane := laneAddr (input c.cpu) i
  let indexed := execute addresses s
  let copied := execute copy indexed
  let prepared := execute readyNegate copied
  let called := callState prepared (negateSite base) (base + 159#64)
  let out := execute BlsFpNeg.X86_64.Standard.fullCode called
  have tables := prior.tables c (fun _ _ _ => rfl)
  have indexedFacts := addressing i ready.pointers ready.pc ready.live (TablesStable.index c tables i)
  obtain ⟨indexObs, addrPath, _, indexCount, indexExact⟩ := local_fragment c .addresses ready.pc
    (prior.loaded c c.placed .wrapper) (address_grants c i ready.pointers ready.pc ready.live) indexedFacts.live
  have seen := prior.append addrPath
  have srcAt : src indexed = lane := indexedFacts.copyFrom
  have dstAt : dst indexed = scratch c.cpu := indexedFacts.copyTo
  have inputLow : copiedRegion lane 6 = slice (fp2Region lane) 0 48 := by
    simp [copiedRegion, slice, fp2Region]
  have tempLow : copiedRegion (scratch c.cpu) 6 = slice (temporary c.cpu) 0 48 := by
    rw [temporary_region]
    simp [copiedRegion, slice, fp2Region]
  have laneFit : (fp2Region lane).Valid := lane_valid c.inputValid i
  have fs : (copiedRegion (src indexed) 6).Valid := by
    rw [srcAt, inputLow]
    exact slice_valid _ 0 48 laneFit (by change 48 ≤ 96; decide) (by decide)
  have ft : (copiedRegion (dst indexed) 6).Valid := by
    rw [dstAt, tempLow]
    exact slice_valid _ 0 48 (temporary_valid c) (by change 48 ≤ 96; decide) (by decide)
  have inputHeld (p : Val) : (copiedRegion (src indexed) 6).Contains p → (BlsFp12Mul.whole (input c.cpu)).Contains p := by
    rw [srcAt, inputLow]
    exact fun h => lane_inside c.inputValid i p (slice_inside _ 0 48 laneFit (by change 48 ≤ 96; decide) (by decide) _ h)
  have tempHeld (p : Val) : (copiedRegion (dst indexed) 6).Contains p → (temporary c.cpu).Contains p := by
    rw [dstAt, tempLow]
    exact slice_inside _ 0 48 (temporary_valid c) (by change 48 ≤ 96; decide) (by decide) p
  have apart : (copiedRegion (dst indexed) 6).Disjoint (copiedRegion (src indexed) 6) :=
    fun p h => c.stackInput p ⟨temporary_inside c p (tempHeld p h.1), inputHeld p h.2⟩
  have copyFacts := copy_prefix indexed indexedFacts.live ft fs (.inr apart) 6 (by decide)
  have copyMem : byteView copied.mem = writeWords (byteView s.mem) (scratch c.cpu) (readWords (byteView s.mem) lane) := by
    change byteView (execute (List.replicate 6 Crypto.BlsFp12Conjugate.X86_64.copyWord).flatten indexed).mem = _
    rw [copyFacts.memory, srcAt, dstAt, indexedFacts.mem, copy_words_exact]
  have copyPC : copied.rip = base + 144#64 := by
    change (execute (List.replicate 6 Crypto.BlsFp12Conjugate.X86_64.copyWord).flatten indexed).rip = _
    rw [copyFacts.pc, indexedFacts.pc, BitVec.add_assoc]
    rfl
  have copySP : copied.regs.get .rsp = scratch c.cpu := copyFacts.stack.trans indexedFacts.pointers.stack
  have copyLoans : DataGrants c.authority copy indexed :=
    copy_grants c.authority indexed indexedFacts.live ft fs apart (fun p h => c.inputRead p (inputHeld p h))
      (fun p h => c.stackWrite p (temporary_inside c p (tempHeld p h))) 6 (by decide)
  obtain ⟨copyObs, copyPath, _, copyCount, copyExact⟩ := local_fragment c .copy indexedFacts.pc
    (seen.loaded c c.placed .wrapper) copyLoans copyFacts.live
  have seen := seen.append copyPath
  have prep := prepare_negate copied copyFacts.live
  have prepPC : prepared.rip = base + 154#64 := by
    change (execute readyNegate copied).rip = _
    rw [prep.2.2.1, copyPC, BitVec.add_assoc]
    rfl
  have prepSP : prepared.regs.get .rsp = scratch c.cpu := prep.2.2.2.2.2.trans copySP
  obtain ⟨prepObs, prepPath, _, prepCount, negPrepExact⟩ := local_fragment c .prepareNegate copyPC
    (seen.loaded c c.placed .wrapper) (prepare_negate_grants c.authority copied) prep.2.2.2.2.1
  have seen := seen.append prepPath
  have enters := callee_transfer c .negate (seen.loaded c c.placed .wrapper) prep.2.2.2.2.1 prepPC prepSP
  have seen := seen.append enters
  have callSP : called.regs.get .rsp = scratch c.cpu - 8#64 := call_sp (base := base) (callee := .negate) |>.trans
    (congrArg (· - 8#64) prepSP)
  have callInput : called.regs.get .rdi = lane + 48#64 := by
    change ((prepared.regs.set .rsp (prepared.regs.get .rsp - 8#64)).get .rdi) = _
    have copiedBP : copied.regs.get .rbp = input c.cpu := copyFacts.srcSaved.trans indexedFacts.pointers.src
    have copiedOff : copied.regs.get .r14 = BitVec.ofNat 64 (96*i.val) :=
      (copyFacts.loopSaved .r14 (by simp)).trans indexedFacts.offset
    rw [Regs.get_set_ne _ _ _ _ (by decide), prep.2.1, copiedBP, copiedOff]
    rfl
  have callOutput : called.regs.get .rsi = scratch c.cpu + 48#64 := by
    change ((prepared.regs.set .rsp (prepared.regs.get .rsp - 8#64)).get .rsi) = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), prep.1, copySP]
  have canonical : (readFp2 (byteView s.mem) lane).canonical := by
    rw [ready.pref.future i (Nat.le_refl _)]
    exact c.reduced i
  have copyFrame (p : Val) (away : ¬(temporary c.cpu).Contains p) :
      (byteView copied.mem).cells p = (byteView s.mem).cells p := by
    rw [copyMem]
    exact write_low_outside c _ _ p away
  have preFrame (p : Val) (awayTemp : ¬(temporary c.cpu).Contains p) (awayChild : ¬(child c.cpu).Contains p) :
      (byteView called.mem).cells p = (byteView s.mem).cells p := by
    have kept := call_outside c .negate prepSP p awayChild
    change (byteView called.mem).cells p = _ at kept
    rw [prep.2.2.2.1] at kept
    exact kept.trans (copyFrame p awayTemp)
  have beforeInput : readFp2 (byteView called.mem) lane = readFp2 (byteView s.mem) lane := by
    apply fp2_bytes_agree _ _ laneFit
    intro p held
    have inInput := lane_inside c.inputValid i p held
    exact preFrame p (fun h => c.stackInput p ⟨temporary_inside c p h, inInput⟩)
      (fun h => c.stackInput p ⟨child_inside c p h, inInput⟩)
  have hi : BlsFpNeg.X86_64.memoryWords called (called.regs.get .rdi) = (readFp2 (byteView s.mem) lane).c1 := by
    rw [native_words, callInput]
    exact congrArg BlsFp2Add.Coefficients.c1 beforeInput
  have neg : NegateReady base c.cpu called i c.authority :=
    negate_args c i rfl prep.2.2.2.2.1 callInput callOutput callSP (call_link (base := base) (callee := .negate))
      (seen.loaded c c.placed .negate) (seen.tables c fun _ _ _ => rfl) (by rw [hi]; exact canonical.2)
  obtain ⟨events, negReplay, result⟩ := negate_effect c i neg
  have negPath : Path base c.authority called events out := by
    simpa only [List.append_nil] using Path.negate negReplay (.nil _)
  have resultMem : byteView out.mem = writeWords (byteView called.mem) (scratch c.cpu + 48#64)
      (negateWords (readFp2 (byteView s.mem) lane).c1) := by
    rw [result.memory, callOutput, hi]
  have lowHere : readWords (byteView called.mem) (scratch c.cpu) = (readFp2 (byteView s.mem) lane).c0 := by
    have keeps := words_agree (byteView called.mem) (byteView copied.mem) (base := scratch c.cpu)
    have fits : (copiedRegion (scratch c.cpu) 6).Valid := dstAt ▸ ft
    have same : readWords (byteView called.mem) (scratch c.cpu) = readWords (byteView copied.mem) (scratch c.cpu) := by
      apply keeps fits
      intro p hit
      have kept := call_outside c .negate prepSP p (fun childHit => temporary_child c p
        ⟨childHit, tempHeld p (dstAt.symm ▸ hit)⟩)
      change (byteView called.mem).cells p = _ at kept
      rw [prep.2.2.2.1] at kept
      exact kept
    rw [same, copyMem]
    apply words_from_read
    intro j
    exact writeWords_word _ _ _ 6 _ j.isLt (by decide)

  have value : readFp2 (byteView out.mem) (scratch c.cpu) =
      ⟨(readFp2 (byteView s.mem) lane).c0, negateWords (readFp2 (byteView s.mem) lane).c1⟩ := by
    rw [resultMem]
    apply congrArg₂ BlsFp2Add.Coefficients.mk
    · exact (original_words _ _ _ _ (lowOutside _)).trans lowHere
    · apply words_from_read
      intro j
      exact writeWords_word _ _ _ 6 _ j.isLt (by decide)
  have keep (j : Fin 6) (r : GPR) (a : Crypto.X86_64.savedReg j = r) (b : r ≠ .rsp) (d : r ≠ .rdi) (e : r ≠ .rsi) :
      out.regs.get r = copied.regs.get r := by
    have prepReg := prepare_register copied copyFacts.live r ⟨d,e⟩
    have callReg : called.regs.get r = prepared.regs.get r := by
      unfold called callState
      exact Regs.get_set_ne _ _ _ _ (Ne.symm b)
    have saved := result.saved j
    rw [a] at saved
    exact saved.trans (callReg.trans prepReg)
  refine ⟨out, _, addrPath.append (copyPath.append (prepPath.append (enters.append negPath))),
     ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, result.pc.trans neg.returnSlot, result.live, value, canonical, ?_⟩, ?_, ?_⟩
  · exact (keep 0 .rbx (by decide) (by decide) (by decide) (by decide)).trans (copyFacts.dstSaved.trans indexedFacts.pointers.dst)
  · exact (keep 1 .rbp (by decide) (by decide) (by decide) (by decide)).trans (copyFacts.srcSaved.trans indexedFacts.pointers.src)
  · exact (keep 2 .r12 (by decide) (by decide) (by decide) (by decide)).trans
      ((copyFacts.loopSaved .r12 (by simp)).trans indexedFacts.pointers.factor)
  · exact (keep 3 .r13 (by decide) (by decide) (by decide) (by decide)).trans
      ((copyFacts.loopSaved .r13 (by simp)).trans indexedFacts.pointers.index)
  · rw [result.stack, callSP, BitVec.sub_add_cancel]
  · exact (keep 4 .r14 (by decide) (by decide) (by decide) (by decide)).trans
      ((copyFacts.loopSaved .r14 (by simp)).trans indexedFacts.offset)
  · exact (keep 5 .r15 (by decide) (by decide) (by decide) (by decide)).trans
      ((copyFacts.loopSaved .r15 (by simp)).trans indexedFacts.degree)
  · intro p awayTemp awayChild
    rw [resultMem]
    exact (write_high_outside c _ _ p awayTemp).trans (preFrame p awayTemp awayChild)
  · have offsets : Fragment.addresses.ops.length = 6 := rfl
    have copiedWords : Fragment.copy.ops.length = 24 := rfl
    have args : Fragment.prepareNegate.ops.length = 2 := rfl
    simp only [List.length_append, List.length_singleton, indexCount, copyCount, prepCount,
      negReplay.event_count, offsets, copiedWords, args, prepareSteps]
    omega
  · refine ⟨indexedFacts, neg, fs, ft, apart, copyPC, copySP, prepPC, prepSP, events, negReplay, ?_⟩
    rw [indexExact, copyExact, negPrepExact]
    rfl

end Crypto.BlsFp12Frobenius.X86_64
