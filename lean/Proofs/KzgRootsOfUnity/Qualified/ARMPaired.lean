import Proofs.KzgRootsOfUnity.Qualified.ARMEnterTrace
import Proofs.KzgRootsOfUnity.Qualified.ARMPreludeTrace
import Proofs.KzgRootsOfUnity.Qualified.ARMFinishTrace
import Proofs.KzgRootsOfUnity.Qualified.ARMLoopTrace
import Proofs.KzgRootsOfUnity.Qualified.ARMScheduled
import Proofs.KzgFrFromU64.ARMTrace

set_option autoImplicit false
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

theorem paired_replay {base : Word} {s t : State} {order : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    (stack : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (dest : s.readReg64 .x1 = t.readReg64 .x1) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v events, events.length ≤ stepBound order ∧
      LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v := by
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
  refine ⟨_, _, _, ?_, walkA.append finA.canonical, walkB.append lastB⟩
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

theorem scheduled_replay {base : Word} {s t : State} {order : Nat} (a : Invocation base s order)
    (env : BorrowEnvironment (scope base s order) (fun _ => True)) (fpcr : BitVec 32)
    {events : List InstructionObservation} (path : LinkedExecution (imageAt base) (borrowedState base s order) events t) :
    ∃ out, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0 ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  obtain ⟨_, real, _, _⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path path s rfl
  have allowed := path.borrowed_accesses a.borrowed.permissions
  obtain ⟨out, scheduled, _, _⟩ := real.scheduled_owned env allowed 0 s rfl (fun _ _ => rfl)
  exact ⟨out, lift_schedule scheduled fpcr⟩

theorem verified_paired {base : Word} {s t : State} {order : Nat}
    (a : Invocation base s order) (b : Invocation base t order)
    (envA : BorrowEnvironment (scope base s order) (fun _ => True))
    (envB : BorrowEnvironment (scope base t order) (fun _ => True)) (fpcrA fpcrB : BitVec 32)
    (stack : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (dest : s.readReg64 .x1 = t.readReg64 .x1) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v events, events.length ≤ stepBound order ∧
      FramedSchedule (imageAt base) envA modelStep (modelEnvironment envA) 0 ⟨s, fpcrA⟩ events ⟨u, fpcrA⟩ ∧
      FramedSchedule (imageAt base) envB modelStep (modelEnvironment envB) 0 ⟨t, fpcrB⟩ events ⟨v, fpcrB⟩ := by
  obtain ⟨_, _, events, bound, left, right⟩ := paired_replay a.borrowed b.borrowed stack input dest link
  obtain ⟨u, runA⟩ := scheduled_replay a envA fpcrA left
  obtain ⟨v, runB⟩ := scheduled_replay b envB fpcrB right
  exact ⟨u, v, events, bound, runA, runB⟩

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
