import Proofs.SHA512Blocks.ARM64OrdinaryUpdatePreludeTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (instructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public call_observation_public)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)
open Crypto.SHA512Blocks.ARM64 (PubliclyAgrees Subcall returned)

set_option maxRecDepth 8192 in
theorem ordinaryUpdateBlocks_trace {base : Word} (a b : Invocation base) (same : a.PubliclyAgrees b) :
    ∃ events, LinkedReplay a.updateGateState events a.updateTailSite ∧ LinkedReplay b.updateGateState events b.updateTailSite ∧
      events.length ≤ 16000 * (a.message.bytes.size / 128) + 16 := by
  let s := a.updateGateState
  let t := b.updateGateState
  let x := ordinaryBlockSite a
  let y := ordinaryBlockSite b
  have size : s.readReg64 .x2 = t.readReg64 .x2 := x.count.trans
    ((congrArg (fun n : Nat => BitVec.ofNat 64 (n / 128)) same.length).trans y.count.symm)
  have view (c : Invocation base) :=
    updatePrelude_replays (updateEntry c.view) (ordinaryUpdateFront c).grants (ordinaryUpdateStage c).pc
      (ordinaryUpdateStage c).text (ordinaryUpdateStage c).running
  have runA := view a
  have runB := view b
  by_cases empty : s.readReg64 .x2 = 0#64
  · have stateA : a.updateTailSite = s := if_pos empty
    have stateB : b.updateTailSite = t := if_pos (size.symm.trans empty)
    exact ⟨[], (congrArg (LinkedReplay s []) stateA).mpr (.nil _ runA.2.2.2),
      (congrArg (LinkedReplay t []) stateB).mpr (.nil _ runB.2.2.2), by simp⟩
  · have other : t.readReg64 .x2 ≠ 0#64 := fun z => empty (size.trans z)
    have pcA := runA.2.1.trans (congrArg ((base + 160#64) + ·) (if_neg (fun z => empty (runA.2.2.1.trans z))))
    have pcB := runB.2.1.trans (congrArg ((base + 160#64) + ·) (if_neg (fun z => other (runB.2.2.1.trans z))))
    have liveA := runA.2.2.2
    have liveB := runB.2.2.2
    have argsA := ordinaryDispatchGrants a
    have argsB := ordinaryDispatchGrants b
    have entryA := direct_effect s pcA argsA.aligned argsA.write
    have entryB := direct_effect t pcB argsB.aligned argsB.write
    obtain ⟨es, prepA, callA⟩ := direct_replays s pcA liveA argsA.aligned argsA.write
      (runA.1.keepCode (ordinaryUpdateStage a).text)
    obtain ⟨fs, prepB, callB⟩ := direct_replays t pcB liveB argsB.aligned argsB.write
      (runB.1.keepCode (ordinaryUpdateStage b).text)
    have stack := x.stack.trans ((congrArg (· - 416#64) same.stack).trans y.stack.symm)
    have publicArgs : PublicRegisters [] s t := ⟨pcA.trans pcB.symm, stack, by simp⟩
    have prepSteps := replay_public prepA prepB publicArgs (by intro h; exact Bool.noConfusion h) (by decide +kernel)
    have branchSteps := congrArg (fun ev => [ev]) (call_observation_public 368#64 prepSteps.2.pc prepSteps.2.stack)
    have callForms : ([fullBranch] : List Arm64.Instr).all linkedInstruction = true := by decide +kernel
    have cast : LinkedReplay (fullSite t) [instructionObservation fullBranch (fullSite s)] (fullEntry t) :=
      (congrArg (fun ev => LinkedReplay (fullSite t) ev (fullEntry t)) branchSteps.symm).mp (LinkedReplay.from callB callForms)
    have equalAddresses : rootBlockAddresses a = rootBlockAddresses b := by
      have start : a.memory.frame.base = b.memory.frame.base := congrArg (· - 1056#64) same.stack
      have input : a.memory.input.base = b.memory.input.base := same.descriptor
      unfold rootBlockAddresses
      rw [start, input, same.offset]
    have addresses : fullAddresses s = fullAddresses t := x.addresses.trans (equalAddresses.trans y.addresses.symm)
    have matched : PubliclyAgrees (fullEntry s) (fullEntry t) := ⟨
      ⟨entryA.target.trans entryB.target.symm, entryA.stack.trans (stack.trans entryB.stack.symm),
       entryA.data.trans ((congrArg Addresses.data addresses).trans entryB.data.symm),
       entryA.context.trans ((congrArg Addresses.hash addresses).trans entryB.context.symm)⟩,
      entryA.pointer.trans ((congrArg (· + 96#64) stack).trans entryB.pointer.symm),
      entryA.link.trans entryB.link.symm⟩
    have admittedA := argsA.borrow.admits pcA liveA argsA.aligned argsA.write
    have admittedB := argsB.borrow.admits pcB liveB argsB.aligned argsB.write
    have adjusted : Subcall (fullEntry t) (s.readReg64 .x2) :=
      (congrArg (Subcall (fullEntry t)) size).mpr admittedB
    obtain ⟨ops, events, coreA, coreB, allowed, bound⟩ := admittedA.publicTrace adjusted matched
    have stateA : a.updateTailSite = returned (fullEntry s) (s.readReg64 .x2).toNat := if_neg empty
    have stateB : b.updateTailSite = returned (fullEntry t) (s.readReg64 .x2).toNat :=
      (if_neg other).trans (congrArg (fun count : Word => returned (fullEntry t) count.toNat) size.symm)
    have ahead := linkLocal (checkStraightLine_permitted fullArgs_checked)
    have endA := (congrArg (LinkedReplay (fullEntry s) events) stateA).mpr (LinkedReplay.from coreA (linkLocal allowed))
    have endB := (congrArg (LinkedReplay (fullEntry t) events) stateB).mpr (LinkedReplay.from coreB (linkLocal allowed))
    refine ⟨_, ((LinkedReplay.from prepA ahead).append (LinkedReplay.from callA callForms)).append endA,
      ((prepSteps.1.symm ▸ LinkedReplay.from prepB ahead).append cast).append endB, ?_⟩
    have count : (s.readReg64 .x2).toNat = a.message.bytes.size / 128 :=
      (congrArg BitVec.toNat x.count).trans (countSize a)
    change events.length ≤ 16000 * (s.readReg64 .x2).toNat + 6 at bound
    rw [count] at bound
    simp only [List.length_append, prepA.event_count, callA.event_count, List.length_singleton]
    have : fullArgs.length ≤ 8 := by decide +kernel
    omega

end Crypto.SHA512Blocks.ARM64.Caller
