import Proofs.SHA512Blocks.X86OrdinaryWrapperTrace

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (entry update)
open Crypto.Ed25519.PublicKey.X86_64 (callerEnter_tracePublic)

theorem updateFetch (base : Val) :
    ∀ v, Crypto.X86_64.FieldReplay.fetch seedDecode update (base + 176#64) v = routineFetch base .update v :=
  fun _ => rfl

private theorem refillObserved {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) :
    blockObservation skipRefill s = blockObservation skipRefill t := by
  simp (config := {decide := true}) [skipRefill, updateNoPartialCode, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, liveS, liveT, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.setRip, Cpu.setFlags, pc]

private theorem gateObserved {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) :
    blockObservation skipBlocks s = blockObservation skipBlocks t := by
  simp (config := {decide := true}) [skipBlocks, updateNoBlocksCode, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, liveS, liveT, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg, Flags.shiftCount, pc]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3100000 in
theorem ordinaryUpdateFrontMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (source : s.regs.get .rdi = t.regs.get .rdi) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) s events (noBlocks (updateEntry s)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t events (noBlocks (updateEntry t)) ∧
      events.length ≤ 200 := by
  obtain ⟨_, initS, initT, nInit⟩ := ordinaryInitMatched left right stack
  have beforeS := callerInitialized left
  have beforeT := callerInitialized right
  have startS := ordinaryUpdateEntry left
  have startT := ordinaryUpdateEntry right
  have setupS := updateArgs_effect (initialized s) beforeS.live
  have setupT := updateArgs_effect (initialized t) beforeT.live
  obtain ⟨_, argsS, argsT, nArgs⟩ := matchedFragment (wrapperFetch base) startS.args startT.args
    (ordinaryTwoMoves_observed .rdi .rsp .rsi .rbx beforeS.live beforeT.live (beforeS.pc.trans beforeT.pc.symm))
  have sameSP := setupS.2.2.1.trans (beforeS.stack.trans ((congrArg (fun p : Val => p - 264#64) stack).trans
    (beforeT.stack.symm.trans setupT.2.2.1.symm)))
  obtain ⟨_, callS, callT, nCall⟩ := matchedCall (wrapperFetch base) startS.call startT.call
    (by decide) wrapperDispatches.2.1 sameSP
  have saveS := ordinaryUpdateSave left
  have saveT := ordinaryUpdateSave right
  have saveSP := startS.stack.trans ((congrArg (fun p : Val => p - 272#64) stack).trans startT.stack.symm)
  have saveEq : blockObservation updateSaveCode (updateEntry s) = blockObservation updateSaveCode (updateEntry t) := by
    rw [ordinaryScalarObs, ordinaryScalarObs]
    exact callerEnter_tracePublic 8 4 (startS.pc.trans startT.pc.symm) saveSP startS.target.live startT.target.live
  obtain ⟨_, savedS, savedT, nSaved⟩ :=
    matchedFragment (updateFetch base) saveS.admission saveT.admission saveEq
  have descS := ordinaryUpdateDescriptor left
  have descT := ordinaryUpdateDescriptor right
  have bothContext := saveS.context.trans ((congrArg (fun p : Val => p - 264#64) stack).trans saveT.context.symm)
  have bothInput := saveS.descriptor.trans (source.trans saveT.descriptor.symm)
  obtain ⟨_, descriptorS, descriptorT, nDesc⟩ := matchedFragment (updateFetch base) descS.admission descT.admission
    (updateDescriptor_observedMatch saveS.live saveT.live (saveS.pc.trans saveT.pc.symm) bothContext bothInput)
  have gateS := ordinaryUpdateGate left
  have gateT := ordinaryUpdateGate right
  obtain ⟨_, refillS, refillT, nRefill⟩ := matchedFragment (updateFetch base) gateS.refill gateT.refill
    (refillObserved descS.live descT.live (descS.pc.trans descT.pc.symm))
  obtain ⟨_, controlS, controlT, nCtrl⟩ := matchedFragment (updateFetch base) gateS.gate gateT.gate
    (gateObserved gateS.firstLive gateT.firstLive (gateS.firstPC.trans gateT.firstPC.symm))
  refine ⟨_, ((((((initS.append argsS).append callS).append savedS).append descriptorS).append refillS).append controlS),
    ((((((initT.append argsT).append callT).append savedT).append descriptorT).append refillT).append controlT), ?_⟩
  simp only [List.length_append, nArgs, nCall, nSaved, nDesc, nRefill, nCtrl]
  have smallArgs : updateArgs.length ≤ 4 := by decide +kernel
  have smallSave : updateSaveCode.length ≤ 16 := by decide +kernel
  have smallDesc : updateDescriptorCode.length ≤ 16 := by decide +kernel
  have smallRefill : skipRefill.length ≤ 4 := by decide +kernel
  have smallGate : skipBlocks.length ≤ 4 := by decide +kernel
  omega

private theorem bufferSetupObserved {s t : Cpu} (aliveS : s.ms = none) (aliveT : t.ms = none)
    (pc : s.rip = t.rip) : blockObservation fullBuffers s = blockObservation fullBuffers t := by
  simp (config := {decide := true}) [fullBuffers, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, aliveS, aliveT, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg, Flags.shiftCount, pc]

private theorem countArgsObserved {s t : Cpu} (aliveS : s.ms = none) (aliveT : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation fullArgs s = blockObservation fullArgs t := by
  simp (config := {decide := true}) [fullArgs, storeCount, pointCount, blockObservation,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, aliveS, aliveT, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip,
    Cpu.setFlags, Cpu.writeOperand, Cpu.setReg, Cpu.writeMem, Cpu.getReg, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, pc, stack]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3300000 in
theorem ordinaryBlocksMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (input : s.regs.get .rdi = t.regs.get .rdi) (offset : m.offset = n.offset)
    (size : m.bytes.size = n.bytes.size) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) (noBlocks (updateEntry s)) events (afterBlocks (updateEntry s)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (noBlocks (updateEntry t)) events (afterBlocks (updateEntry t)) ∧
      events.length ≤ 10008 * (m.bytes.size / 128) + 64 := by
  let us := updateEntry s
  let ut := updateEntry t
  let ns := blockCount us
  let nt := blockCount ut
  let coreS := compressorEntry us
  let coreT := compressorEntry ut
  have gateS := ordinaryUpdateGate left
  have gateT := ordinaryUpdateGate right
  have count : ns = nt := gateS.count.trans ((congrArg (fun t : Nat => BitVec.ofNat 64 t >>> 7) size).trans gateT.count.symm)
  by_cases empty : ns = 0#64
  · have other : nt = 0#64 := count.symm.trans empty
    have doneS : afterBlocks us = noBlocks us := if_pos empty
    have doneT : afterBlocks ut = noBlocks ut := if_pos other
    exact ⟨[], doneS.symm ▸ .nil _, doneT.symm ▸ .nil _, Nat.zero_le _⟩
  · have other : nt ≠ 0#64 := fun no => empty (count.trans no)
    have placeS := ordinaryBlockDispatch left empty
    have placeT := ordinaryBlockDispatch right other
    have preS := fullBuffers_effect (noBlocks us) gateS.running
    have preT := fullBuffers_effect (noBlocks ut) gateT.running
    have pcS : (noBlocks us).rip = base + 326#64 := gateS.pc.trans (if_neg empty)
    have pcT : (noBlocks ut).rip = base + 326#64 := gateT.pc.trans (if_neg other)
    have samePC := pcS.trans pcT.symm
    obtain ⟨_, headS, headT, nHead⟩ := matchedFragment (updateFetch base) placeS.buffers placeT.buffers
      (bufferSetupObserved gateS.running gateT.running samePC)
    have prepPC := preS.1.trans ((congrArg (· + 16#64) samePC).trans preT.1.symm)
    have gateSP := gateS.stack.trans ((congrArg (fun p : Val => p - 328#64) stack).trans gateT.stack.symm)
    have prepSP := preS.2.2.1.trans (gateSP.trans preT.2.2.1.symm)
    obtain ⟨_, argsS, argsT, nArgs⟩ := matchedFragment (updateFetch base) placeS.args placeT.args
      (countArgsObserved preS.2.1 preT.2.1 prepPC prepSP)
    have callSP := (dynamic_count_prepared (fullPrepared us) preS.2.1).2.2.1.trans
      (prepSP.trans (dynamic_count_prepared (fullPrepared ut) preT.2.1).2.2.1.symm)
    obtain ⟨_, callS, callT, nCall⟩ := matchedCall (updateFetch base) placeS.call placeT.call
      (by decide) fullDecode.2.2.2 callSP
    have corePC : coreS.rip = coreT.rip := placeS.pc.trans placeT.pc.symm
    have coreSP : coreS.regs.get .rsp = coreT.regs.get .rsp :=
      placeS.stack.trans ((congrArg (fun p : Val => p - 336#64) stack).trans placeT.stack.symm)
    have coreIn : coreS.regs.get .rsi = coreT.regs.get .rsi :=
      placeS.payload.trans ((congrArg₂ (· + ·) input (congrArg (BitVec.ofNat 64) offset)).trans placeT.payload.symm)
    have coreOut : coreS.regs.get .rdi = coreT.regs.get .rdi :=
      placeS.context.trans ((congrArg (fun p : Val => p - 264#64) stack).trans placeT.context.symm)
    have countPtr : coreS.regs.get .rdx = coreT.regs.get .rdx :=
      placeS.countPointer.trans ((congrArg (fun p : Val => p - 328#64) stack).trans placeT.countPointer.symm)
    have subS := ordinaryBlockSubcall left empty
    have subT : Subcall coreT ns := count.symm ▸ ordinaryBlockSubcall right other
    obtain ⟨_, es, runS, runT, cost⟩ := subS.publicTrace subT ⟨⟨corePC, coreSP, coreIn⟩, coreOut⟩ countPtr
    have nativeS := linkedCompressor runS placeS.pc (updateCoreAuthority left empty)
    have prepared : BlockReplay coreT.rip (authority coreT (snapshot coreT ns))
        coreT _ es (returned ns.toNat coreT) := corePC ▸ runT
    have authorityT : AuthorityFlows (authority coreT (snapshot coreT ns)) (logicalAuthority base t n extentT) :=
      count.symm ▸ updateCoreAuthority right other
    have nativeT := linkedCompressor prepared placeT.pc authorityT
    have doneS : afterBlocks us = returned ns.toNat coreS := if_neg empty
    have doneT : afterBlocks ut = returned ns.toNat coreT :=
      (if_neg other).trans (congrArg (fun q : Val => returned q.toNat coreT) count.symm)
    refine ⟨_, doneS.symm ▸ (((headS.append argsS).append callS).append nativeS),
      doneT.symm ▸ (((headT.append argsT).append callT).append nativeT), ?_⟩
    have h : fullBuffers.length ≤ 8 := by decide +kernel
    have j : fullArgs.length ≤ 4 := by decide +kernel
    have numeric : ns.toNat = m.bytes.size / 128 := logicalCountSize left
    simp only [List.length_append, nHead, nArgs, nCall]
    rw [numeric] at cost
    omega

end Crypto.SHA512Blocks.X86_64.Caller
