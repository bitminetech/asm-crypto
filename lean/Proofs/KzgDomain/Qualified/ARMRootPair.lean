import Proofs.KzgDomain.Qualified.ARMRootsRun
import Proofs.KzgRootsOfUnity.Qualified.ARMEnterTrace
import Proofs.KzgRootsOfUnity.Qualified.ARMPreludeTrace
import Proofs.KzgRootsOfUnity.Qualified.ARMFinishTrace
import Proofs.KzgRootsOfUnity.Qualified.ARMLoopTrace
import Proofs.KzgRootsOfUnity.Qualified.ARMScheduled
import Proofs.KzgFrFromU64.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (BorrowEnvironment InstructionObservation instructionObservation observedAccessEvent)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents decodedEvents_length)
open Crypto.Kzg.FrPow.ARM64 (Restoration FramedSchedule modelStep modelEnvironment lift_schedule)

private theorem loop_restoration {base : Word} {s u v : State} {order : Nat}
    (c : ScopedInvocation base s order) (loop : LoopResult base u v order 1)
    (stack : u.sp = locals s) (ptr : u.readReg64 .x19 = s.readReg64 .x1)
    (stored : ∀ p, (saveArea s).Contains p → u.mem.cells p = (frameMem s 96).cells p)
    {events : List InstructionObservation} (path : LinkedExecution (imageAt base) s events v) :
    Restoration s (returnedFromLocals v) := by
  apply restoration c.toInvocation path (loop.stack.trans stack)
  intro p member
  exact (loop.frame p (by
    rw [ptr]; exact fun h => c.localSeparate p ⟨saveArea_inside c.toInvocation member, h⟩)).trans (stored p member)

theorem domain_paired_replay {base : Word} {s t : State} {order : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    (stack : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (dest : s.readReg64 .x1 = t.readReg64 .x1) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v events, events.length ≤ stepBound order ∧
      LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v ∧
      u.pc = s.readReg64 .lr ∧ v.pc = t.readReg64 .lr := by
  obtain ⟨_, beforeA, traceA⟩ := before_table a
  obtain ⟨_, beforeB, traceB⟩ := before_table b
  obtain ⟨beforeGenA, k, orderA, low, high, prepA, c, a₀, a₁, a₂, convertA, countA, genA,
    genSpA, inA, outA, retA, powerA, powerEdgeA, powSpA, baseA, expA, pointA, retPowA, valA, finalA⟩ := traceA.staged
  obtain ⟨beforeGenB, j, orderB, lowB, highB, prepB, d, b₀, b₁, b₂, convertB, countB, genB,
    genSpB, inB, outB, retB, powerB, powerEdgeB, powSpB, baseB, expB, pointB, retPowB, valB, finalB⟩ := traceB.staged
  have sameK : j = k := by
    by_contra h
    rcases lt_or_gt_of_ne h with less | more
    · have strict : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) less
      omega
    · have strict : 2 ^ k < 2 ^ j := Nat.pow_lt_pow_right (by decide : 1 < 2) more
      omega
  subst j
  have localSP : locals s = locals t := congrArg (· - 176#64) stack
  obtain ⟨entrySize, entryA⟩ := a.toInvocation.canonicalEntry
  obtain ⟨_, entryB⟩ := b.toInvocation.canonicalEntry
  have grantsA := a.preludeGrants entryA
  have grantsB := b.preludeGrants entryB
  have preludePublic := prelude_events low high
    ((entered_fields s).2.2.2.2.2.trans (a.orderValue.trans (congrArg (BitVec.ofNat 64) orderA)))
    ((entered_fields t).2.2.2.2.2.trans (b.orderValue.trans (congrArg (BitVec.ofNat 64) orderA)))
    (by rw [(entered_fields s).1, a.pc]) (by rw [(entered_fields t).1, b.pc])
    ((entered_fields s).2.1.trans (localSP.trans (entered_fields t).2.1.symm)) grantsA grantsB
  rw [← entry_events a.toInvocation.saveGrants b.toInvocation.saveGrants (a.pc.trans b.pc.symm) stack input
      a.toInvocation.orderReadable b.toInvocation.orderReadable] at entryB
  rw [← preludePublic] at prepB
  rw [← localSP] at genB powerEdgeB
  have sameGen : Crypto.Kzg.FrFromU64.ARM64.SamePublic c d :=
    ⟨genSpA.trans (localSP.trans genSpB.symm), outA.trans (dest.trans outB.symm),
      inA.trans ((congrArg (· + 64#64) localSP).trans inB.symm), retA.trans retB.symm⟩
  have conversionA := lift_from_u64 convertA.linked
  have conversionB := lift_from_u64 convertB.linked
  rw [← Crypto.Kzg.FrFromU64.ARM64.public_trace sameGen convertA convertB] at conversionB
  have publicExp : Crypto.Kzg.FrPow.ARM64.exponentAt powerA.cpu = Crypto.Kzg.FrPow.ARM64.exponentAt powerB.cpu := by
    unfold Crypto.Kzg.FrPow.ARM64.exponentAt
    exact congrArg Crypto.Kzg.FrPow.ExponentWords.ofNat (valA.trans valB.symm)
  have samePow : Crypto.Kzg.FrPow.ARM64.PublicCall powerA.cpu powerB.cpu :=
    ⟨powSpA.trans (localSP.trans powSpB.symm), baseA.trans (dest.trans baseB.symm),
      expA.trans (localSP.trans expB.symm), pointA.trans ((congrArg (· + 32#64) localSP).trans pointB.symm),
      retPowA.trans retPowB.symm, publicExp⟩
  obtain ⟨_, powLen, runA, runB⟩ := Crypto.Kzg.FrPow.ARM64.paired powerA powerB samePow
  have poweredA := lift_power runA
  have poweredB := lift_power runB
  rw [finalA] at poweredA
  rw [finalB] at poweredB
  obtain ⟨u, _, readyA, dA, spA, savesA, firstGrantsA, firstA⟩ := start_loop a beforeA
  obtain ⟨v, _, readyB, dB, spB, savesB, firstGrantsB, firstB⟩ := start_loop b beforeB
  have readyStack := beforeA.stack.trans (localSP.trans beforeB.stack.symm)
  have readyDest := beforeA.destination.trans (dest.trans beforeB.destination.symm)
  rw [← first_events beforeA.pc beforeB.pc readyStack readyDest firstGrantsA firstGrantsB] at firstB
  obtain ⟨_, loopA⟩ := run_loop readyA
  obtain ⟨_, loopB⟩ := run_loop readyB
  have shared : SameLoopInputs u v :=
    ⟨spA.trans (localSP.trans spB.symm), dA.trans (dest.trans dB.symm)⟩
  obtain ⟨_, loopLen, tableA, tableB⟩ := loop_paired readyA readyB shared loopA loopB
  have walkA := ((((((entryA.append prepA).append genA).append conversionA).append powerEdgeA).append poweredA).append firstA).append tableA
  have walkB := ((((((entryB.append prepB).append genB).append conversionB).append powerEdgeB).append poweredB).append firstB).append tableB
  have restoreA := loop_restoration a loopA spA dA savesA walkA
  have restoreB := loop_restoration b loopB spB dB savesB walkB
  have finA := finish_path restoreA loopA.pc loopA.live (walkA.keeps_code (a.loaded .roots))
  have finB := finish_path restoreB loopB.pc loopB.live (walkB.keeps_code (b.loaded .roots))
  have lastB := finB.canonical
  rw [← finish_events restoreA restoreB (loopA.pc.trans loopB.pc.symm)
    (loopA.stack.trans (shared.1.trans loopB.stack.symm)) link] at lastB
  refine ⟨_, _, _, ?_, walkA.append finA.canonical, walkB.append lastB, finA.pc, finB.pc⟩
  have preludeLen : (preludeTrace (entered s)).length = 19 := by
    simp [preludeTrace, preludePrefixTrace, decodedEvents_length]
    decide
  simp only [List.length_append, List.length_singleton] at countA
  have powBound := powLen.trans_le (Crypto.Kzg.FrPow.ARM64.count_bound _)
  have genLen : (generatorEvents base (locals s) ++ [Callee.convert.event base (locals s)]).length = 5 := rfl
  have edgeLen : (powerEvents base (locals s) ++ [Callee.pow.event base (locals s)]).length = 4 := rfl
  simp only [List.length_append, entrySize, List.length_singleton, preludeLen, genLen, edgeLen, decodedEvents_length, loopLen,
    show finishCode.length = 9 from rfl, show setFirst.length = 8 from rfl, stepBound]
  omega

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64

namespace Crypto.Kzg.Domain.Qualified.ARM64

open Arm64 (Instr Program State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

private theorem memory_decodes {p : Program} {s : State} {inst : Instr}
    (fetched : p.fetchMem s.mem s.pc = some inst) : Arm64.decode (s.mem.read32 s.pc) = some inst := by
  unfold Program.fetchMem at fetched
  split at fetched
  · contradiction
  · split at fetched
    · contradiction
    · split at fetched
      · contradiction
      · exact fetched

theorem completed_trace {CodeTag : Type} {images : CodeTag → Program} {s t u : State}
    {left right : List InstructionObservation} {target : Word}
    (stopped : ∀ code, (images code).fetch target = none)
    (one : LinkedExecution images s left t) (two : LinkedExecution images s right u)
    (returnA : t.pc = target) (returnB : u.pc = target) : left = right := by
  induction one generalizing u right with
  | nil s _ =>
    cases two with
    | nil => rfl
    | step _ _ declared _ _ =>
      rw [returnA, stopped] at declared
      contradiction
  | @step s t op tag tail admitted running declared fetched rest ih =>
    cases two with
    | nil =>
      rw [returnB, stopped] at declared
      contradiction
    | @step _ _ other _ _ allowed ready site actual remaining =>
      have same := Option.some.inj ((memory_decodes fetched).symm.trans (memory_decodes actual))
      subst other
      rw [ih remaining returnA returnB]

private theorem read_word_room {prog : Arm64.Program} {off : Nat} {word : BitVec 32}
    (h : prog.readWordOff off = some word) : off % 4 = 0 ∧ off + 4 ≤ prog.code.length := by
  unfold Arm64.Program.readWordOff at h
  split at h
  · contradiction
  · rename_i aligned
    have alignment : off % 4 = 0 := by simpa only [not_not] using aligned
    split at h
    · rename_i a b c d rest shape
      have size := congrArg List.length shape
      simp only [List.length_drop, List.length_cons] at size
      exact ⟨alignment, by omega⟩
    · contradiction

private theorem fetch_beyond {base pc : Word} {program : Program}
    (place : program.base = base) (codeFits : program.code.length ≤ (pc - base).toNat) :
    program.fetch pc = none := by
  cases hit : program.fetch pc with
  | none => rfl
  | some op =>
    unfold Program.fetch at hit
    split at hit
    · contradiction
    · change (program.readWordOff (pc - program.base).toNat).bind Arm64.decode = some op at hit
      cases bytes : program.readWordOff (pc - program.base).toNat with
      | none => rw [bytes] at hit; contradiction
      | some bytes =>
        have bound := (read_word_room bytes).2
        rw [place] at bound
        omega

private theorem cancelled_offsets (base a b : Word) :
    (base + a) - (base + b) = a - b := by
  rw [← BitVec.sub_sub, BitVec.add_comm base a, BitVec.add_sub_cancel]

private def imageDelta : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code → Word
  | .roots => BitVec.ofInt 64 arm64RootsDelta
  | .fromU64 => BitVec.ofInt 64 arm64RootsDelta + BitVec.ofInt 64 Crypto.Kzg.RootsOfUnity.Qualified.arm64FromU64Delta
  | .power => BitVec.ofInt 64 arm64RootsDelta + BitVec.ofInt 64 Crypto.Kzg.RootsOfUnity.Qualified.arm64PowerDelta
  | .multiply => BitVec.ofInt 64 arm64RootsDelta + BitVec.ofInt 64 Crypto.Kzg.RootsOfUnity.Qualified.arm64MultiplyDelta

private theorem image_origin (base : Word) (tag : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code) :
    (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).base = base + imageDelta tag := by
  cases tag
  · rfl
  all_goals
    unfold imageDelta
    rw [← BitVec.add_assoc]
    rfl

private theorem image_size (base : Word) (tag : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code) :
    (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).code.length =
      (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt 0 tag).code.length := by
  cases tag <;> simp only [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt,
    Crypto.Kzg.RootsOfUnity.Qualified.ARM64.image, Crypto.Kzg.FrFromU64.ARM64.codeImage,
    Crypto.Kzg.FrPow.ARM64.powerImage, Crypto.Kzg.FrMul.ARM64.program, Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]

private theorem roots_return_outside (base : Word) (tag : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code) :
    (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) tag).fetch (base + 44#64) = none := by
  apply fetch_beyond (image_origin base tag)
  rw [cancelled_offsets, image_size base tag]
  cases tag <;> decide +kernel

theorem paired_roots_trace {base : Word} {s t a a' b b' : State} {left : Invocation base s} {right : Invocation base t}
    {envA : Environment base s} {envB : Environment base t}
    {tickA tickB : Nat} {traceA traceB : List InstructionObservation}
    (runA : RootsRun (start := a) left envA tickA traceA a')
    (runB : RootsRun (start := b) right envB tickB traceB b')
    (stack : s.sp = t.sp) (output : s.readReg64 .x0 = t.readReg64 .x0) : traceA = traceB := by
  have ra := roots_entry_registers base s
  have rb := roots_entry_registers base t
  have sharedStack : (rootsEntry base s).sp = (rootsEntry base t).sp :=
    ra.2.1.trans ((congrArg (· - 96#64) stack).trans rb.2.1.symm)
  have sharedInput : (rootsEntry base s).readReg64 .x0 = (rootsEntry base t).readReg64 .x0 :=
    ra.2.2.1.trans ((congrArg (fun pc => inputAddress pc arm64RootsOrderDelta)
      (left.pc.trans right.pc.symm)).trans rb.2.2.1.symm)
  have sharedOutput : (rootsEntry base s).readReg64 .x1 = (rootsEntry base t).readReg64 .x1 :=
    ra.2.2.2.1.trans (output.trans rb.2.2.2.1.symm)
  have linkA : (rootsEntry base s).readReg64 .lr = base + 44#64 := ra.2.2.2.2.2.1
  have linkB : (rootsEntry base t).readReg64 .lr = base + 44#64 := rb.2.2.2.2.2.1
  obtain ⟨u, v, trace, _, pairedA, pairedB, retU, retV⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.ARM64.domain_paired_replay
      left.native_roots.borrowed right.native_roots.borrowed sharedStack sharedInput sharedOutput (linkA.trans linkB.symm)
  obtain ⟨endA, rawA, sameA, _⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path pairedA (rootsEntry base s) rfl
  obtain ⟨endB, rawB, sameB, _⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path pairedB (rootsEntry base t) rfl
  rw [sameA] at retU
  rw [sameB] at retV
  obtain ⟨_, serialA, retA⟩ := runA.serial
  obtain ⟨_, serialB, retB⟩ := runB.serial
  exact (completed_trace (roots_return_outside base) serialA rawA retA (retU.trans linkA)).trans
    (completed_trace (roots_return_outside base) rawB serialB (retV.trans linkB) retB)

end Crypto.Kzg.Domain.Qualified.ARM64
