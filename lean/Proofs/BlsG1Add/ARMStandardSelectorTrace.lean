import Proofs.BlsG1Add.ARMSelectorPrefixTrace
import Proofs.BlsG1Add.ARMStandardSelectorComplete
import Proofs.ARM64.ImportedTraceRelation
import Proofs.BlsG1Double.ARMTranscriptTrace

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add.ARM64

attribute [local irreducible] predicates didFill readyLoop selectLoop

open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.BlsG1Double.ARM64 (observed)

structure SelectorPublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  first : s.readReg64 .x0 = t.readReg64 .x0
  second : s.readReg64 .x1 = t.readReg64 .x1
  dst : s.readReg64 .x2 = t.readReg64 .x2
  work : s.readReg64 .x3 = t.readReg64 .x3
  ret : s.readReg64 .lr = t.readReg64 .lr

private theorem return_observations (s : State) :
    Crypto.HMACSHA256.ARM64.decodedEvents selectorReturnCode s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,⟨s.pc+4#64,s.readReg64 .lr,s.sp,s.sp,[]⟩] := rfl

private theorem return_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    Crypto.HMACSHA256.ARM64.decodedEvents selectorReturnCode s =
      Crypto.HMACSHA256.ARM64.decodedEvents selectorReturnCode t := by
  rw [return_observations,return_observations,pc,sp,link]

theorem selector_public {base : BitVec 64} {s t : State} {left right : List InstructionObservation}
    (same : SelectorPublic s t)
    (a : SelectorTranscript base s left) (b : SelectorTranscript base t right) : left = right := by
  obtain ⟨setupS, loopS, tailS, prepS, rfl, rfl, rfl⟩ := a.stages
  obtain ⟨setupT, loopT, tailT, prepT, rfl, rfl, rfl⟩ := b.stages
  obtain ⟨predS, poolS, fillS, readyS, predRunS, poolRunS, fillRunS, readyRunS, rfl⟩ := prepS.stages
  obtain ⟨predT, poolT, fillT, readyT, predRunT, poolRunT, fillRunT, readyRunT, rfl⟩ := prepT.stages
  have fs := predicate_facts s a.reads
  have ft := predicate_facts t b.reads
  have predPC := fs.effect.pc.trans ((congrArg (·+288#64) same.pc).trans ft.effect.pc.symm)
  have predSp := fs.effect.sp.trans (same.sp.trans ft.effect.sp.symm)
  have lx : predS = predT := by
    rw [predRunS.decoded_events, predRunT.decoded_events, predicate_trace _ a.reads, predicate_trace _ b.reads,
      same.pc, same.sp, same.first, same.second, same.work]
  have pl : poolS = poolT := by
    rw [poolRunS.decoded_events, poolRunT.decoded_events, pool_trace, pool_trace, predPC, predSp]
  have ps := locate_pool (predicates s)
  have pt := locate_pool (predicates t)
  have eqPC : (poolEntry s).pc = (poolEntry t).pc :=
    ps.2.2.2.1.trans ((congrArg (· + 12#64) predPC).trans pt.2.2.2.1.symm)
  have eqSP : (poolEntry s).sp = (poolEntry t).sp :=
    (pool_stack (predicates s)).trans (predSp.trans (pool_stack (predicates t)).symm)
  have eqPool := (pool_position s).1.trans ((congrArg (·-3944#64) predPC).trans (pool_position t).1.symm)
  have eqDst := (pool_position s).2.trans ((fs.keep.regs 3#5 (by decide)).trans
    (same.work.trans ((ft.keep.regs 3#5 (by decide)).symm.trans (pool_position t).2.symm)))
  have fi : fillS = fillT := by
    rw [fillRunS.decoded_events, fillRunT.decoded_events, materialize_pairs,
      fill_trace _ a.fill 3 (by decide), fill_trace _ b.fill 3 (by decide), eqPC, eqSP, eqPool, eqDst]
  have fillEffectS : FillFacts (poolEntry s) (didFill s) 3 := by
    unfold didFill; rw [materialize_pairs]; exact fill_result _ a.fill _ (by decide)
  have fillEffectT : FillFacts (poolEntry t) (didFill t) 3 := by
    unfold didFill; rw [materialize_pairs]; exact fill_result _ b.fill _ (by decide)
  have done : readyS = readyT := by
    rw [readyRunS.decoded_events, readyRunT.decoded_events, setup_trace, setup_trace,
      fillEffectS.pc, fillEffectT.pc, fillEffectS.sp, fillEffectT.sp, eqPC, eqSP]
  have publicLoop : LoopPublic (readyLoop s) (readyLoop t) := by
    refine ⟨a.prepared.pc.trans ((congrArg (·+376#64) same.pc).trans b.prepared.pc.symm),
      a.prepared.sp.trans (same.sp.trans b.prepared.sp.symm), ?_,
      a.prepared.dst.trans (same.dst.trans b.prepared.dst.symm), a.prepared.counter.trans b.prepared.counter.symm⟩
    intro c
    cases c
    · exact a.prepared.first.trans (same.first.trans b.prepared.first.symm)
    · exact a.prepared.second.trans (same.second.trans b.prepared.second.symm)
    · exact a.prepared.generic.trans ((congrArg (·+576#64) same.work).trans b.prepared.generic.symm)
    · exact a.prepared.doubled.trans ((congrArg (·+288#64) same.work).trans b.prepared.doubled.symm)
    · exact a.prepared.infinity.trans (same.work.trans b.prepared.infinity.symm)
  have walked := loop_public publicLoop a.grants b.grants a.prepared.counter b.prepared.counter 9 (by decide)
  have lastS := selection_loop (readyLoop s) a.grants a.prepared.counter 9 (by decide)
  have lastT := selection_loop (readyLoop t) b.grants b.prepared.counter 9 (by decide)
  have tail : Crypto.HMACSHA256.ARM64.decodedEvents selectorReturnCode (selectLoop (readyLoop s) 9) =
      Crypto.HMACSHA256.ARM64.decodedEvents selectorReturnCode (selectLoop (readyLoop t) 9) := by
    have samePC := lastS.pc.trans (congrArg (fun p => if (9:Nat) = 9 then p+80#64 else p) publicLoop.pc)
      |>.trans lastT.pc.symm
    have sameSP := lastS.sp.trans (publicLoop.sp.trans lastT.sp.symm)
    have sameLR := lastS.ret.trans (a.prepared.lr.trans (same.ret.trans (b.prepared.lr.symm.trans lastT.ret.symm)))
    exact return_public samePC sameSP sameLR
  rw [lx,pl,fi,done,walked,tail]

end Crypto.BlsG1Add.Standard.ARM64
