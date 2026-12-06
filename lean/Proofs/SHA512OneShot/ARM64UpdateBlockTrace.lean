import Proofs.SHA512OneShot.ARM64CallerBlocks
import Proofs.Ed25519PublicKey.ARM64SHA512WrapperControlTrace

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded address_delta loaded_fetch_of_fetch)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay decodeAt)
open Crypto.Reference.SHA512Block (Word Block)
open Crypto.SHA512Block.ARM64 (SeedRoutine updateShortCode updateSetup_decodes blockProgram hashAddress)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)

theorem localLinkedForms {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

private def gateEvents (pc sp count : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + (if count >>> 7 = 0#64 then 24#64 else 8#64), sp, sp, []⟩]

private theorem gateObserved (s : Arm64.State) :
    decodedEvents updateShortCode s = gateEvents s.pc s.sp (s.readReg64 .x21) := by
  by_cases empty : s.regs.regs 21#5 >>> 7 = 0#64 <;>
    simp (config := {decide := true}) [decodedEvents, gateEvents, instructionObservation, dataAccesses,
      updateShortCode, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.write, empty, BitVec.add_assoc]

private def callArgs := fullCall.take 3
private def blockBranch : Arm64.Instr := .bl 304#64

private theorem callArgsView (s : Arm64.State) :
    (runDecoded callArgs s).pc = s.pc + 12#64 ∧
    (runDecoded callArgs s).sp = s.sp ∧ (runDecoded callArgs s).status = s.status := by
  simp (config := {decide := true}) [callArgs, fullCall, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.execAddSubShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.evalAddSub,
    Arm64.checkRegSPAligned, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

private theorem argsObserved (s : Arm64.State) :
    decodedEvents callArgs s = [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
      ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩, ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩] := by
  simp (config := {decide := true}) [callArgs, fullCall, decodedEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.execAddSubShift, Arm64.shiftVal, Arm64.shift64,
    Arm64.evalLogical, Arm64.evalAddSub, Arm64.checkRegSPAligned, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, BitVec.add_assoc]

set_option maxRecDepth 8192 in
private theorem blockBranchReplay {base : Word} {s : Arm64.State}
    (pc : s.pc = base + 160#64) (code : (SeedRoutine.update.image base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    Replay (SeedRoutine.update.image base) s [blockBranch] [instructionObservation blockBranch s]
      (runDecoded [blockBranch] s) := by
  have offset : (s.pc - base).toNat = 160 := by rw [pc, address_delta]; rfl
  have decoded : (SeedRoutine.update.image base).fetch s.pc = some blockBranch := by
    change ((SeedRoutine.update.image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [offset]
    exact (show decodeAt SeedRoutine.update.image 160 = some blockBranch by decide +kernel)
  exact .step live decoded (loaded_fetch_of_fetch code decoded) (.nil _ live)

set_option maxRecDepth 8192 in
theorem fullCall_trace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 148#64) (pcT : t.pc = base + 148#64)
    (textS : (SeedRoutine.update.image base).CodeLoaded s.mem) (textT : (SeedRoutine.update.image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded fullCall s) ∧ LinkedReplay t es (runDecoded fullCall t) ∧ es.length = 4 := by
  let u := runDecoded callArgs s
  let v := runDecoded callArgs t
  have check : checkStraightLine SeedRoutine.update.image 148 callArgs = true := by decide +kernel
  have a := callArgsView s
  have b := callArgsView t
  obtain ⟨es, x⟩ := fragment_replay check pcS textS (a.2.2.trans liveS)
  obtain ⟨_, y⟩ := fragment_replay check pcT textT (b.2.2.trans liveT)
  have obs : decodedEvents callArgs s = decodedEvents callArgs t := by
    rw [argsObserved s, argsObserved t, pcS, pcT, sp]
  have eq := x.decoded_events.trans (obs.trans y.decoded_events.symm)
  have siteS : u.pc = base + 160#64 := by rw [show u.pc = _ from a.1, pcS, BitVec.add_assoc]; rfl
  have siteT : v.pc = base + 160#64 := by rw [show v.pc = _ from b.1, pcT, BitVec.add_assoc]; rfl
  have forms := checkStraightLine_permitted check
  have p := blockBranchReplay siteS (x.keeps_code forms textS) (a.2.2.trans liveS)
  have q := blockBranchReplay siteT (y.keeps_code forms textT) (b.2.2.trans liveT)
  have branchMatch : instructionObservation blockBranch u = instructionObservation blockBranch v := by
    change (⟨u.pc, u.pc + 304#64, u.sp, u.sp, []⟩ : InstructionObservation) =
      ⟨v.pc, v.pc + 304#64, v.sp, v.sp, []⟩
    rw [siteS, siteT, show u.sp = _ from a.2.1, show v.sp = _ from b.2.1, sp]
  have branchForm : [blockBranch].all linkedInstruction = true := by decide +kernel
  refine ⟨_, (LinkedReplay.from x (localLinkedForms forms)).append (LinkedReplay.from p branchForm),
    (eq.symm ▸ LinkedReplay.from y (localLinkedForms forms)).append
      ((congrArg (fun event => [event]) branchMatch).symm ▸ LinkedReplay.from q branchForm), ?_⟩
  rw [List.length_append, x.event_count]
  rfl

set_option maxRecDepth 8192 in
private theorem updateBlocks_trace {base : Word} {s t : Arm64.State} (left right : List Block)
    (readyA : UpdateBlockInput s left) (readyB : UpdateBlockInput t right) (lengths : left.length = right.length)
    (matchSP : s.sp = t.sp) (input : s.readReg64 .x20 = t.readReg64 .x20) (hash : s.readReg64 .x19 = t.readReg64 .x19)
    (count : s.readReg64 .x21 = t.readReg64 .x21) (cursorS : s.pc = base + 300#64) (cursorT : t.pc = base + 300#64)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (textA : (SeedRoutine.update.image (base + 160#64)).CodeLoaded s.mem)
    (textB : (SeedRoutine.update.image (base + 160#64)).CodeLoaded t.mem)
    (blockTextA : (blockProgram (base + 624#64)).CodeLoaded s.mem)
    (blockTextB : (blockProgram (base + 624#64)).CodeLoaded t.mem) :
    ∃ es, LinkedReplay s es (updateAfterBlocks left s) ∧ LinkedReplay t es (updateAfterBlocks right t) ∧
      es.length ≤ 16000 * left.length + 16 := by
  let u := updateGate s
  let v := updateGate t
  have ga := updateBlockGate_effect s
  have gb := updateBlockGate_effect t
  have pcA : s.pc = base + 160#64 + BitVec.ofNat 64 140 := by
    rw [BitVec.add_assoc]
    exact cursorS
  have pcB : t.pc = base + 160#64 + BitVec.ofNat 64 140 := by
    rw [BitVec.add_assoc]
    exact cursorT
  obtain ⟨_, gateA⟩ := fragment_replay updateSetup_decodes.2.1 pcA textA (ga.status.trans liveS)
  obtain ⟨_, gateB⟩ := fragment_replay updateSetup_decodes.2.1 pcB textB (gb.status.trans liveT)
  have obs : decodedEvents updateShortCode s = decodedEvents updateShortCode t := by
    rw [gateObserved s, gateObserved t, pcA, pcB, matchSP, count]
  have gateSame := gateA.decoded_events.trans (obs.trans gateB.decoded_events.symm)
  have gateForms := localLinkedForms (checkStraightLine_permitted updateSetup_decodes.2.1)
  have prefixA := LinkedReplay.from gateA gateForms
  have prefixB := gateSame.symm ▸ LinkedReplay.from gateB gateForms
  by_cases empty : left = []
  · have emptyB : right = [] := List.length_eq_zero_iff.mp (by rw [← lengths, empty]; rfl)
    rw [updateAfterBlocks, updateAfterBlocks, empty, emptyB]
    exact ⟨_, prefixA, prefixB, by rw [gateA.event_count]; decide⟩
  · have nonemptyB : right ≠ [] := fun h => empty (List.length_eq_zero_iff.mp (by rw [lengths, h]; rfl))
    have nonzero (blocks : List Block) (w : Word) (h : w = BitVec.ofNat 64 blocks.length)
        (fit : blocks.length < 2^64) (ne : blocks ≠ []) : w ≠ 0#64 := by
      intro z
      have val := congrArg BitVec.toNat (h.symm.trans z)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at val
      exact ne (List.length_eq_zero_iff.mp val)
    have na := nonzero left _ readyA.count readyA.fits empty
    have nb := nonzero right _ readyB.count readyB.fits nonemptyB
    have siteA : u.pc = base + 160#64 + 148#64 := by
      rw [show u.pc = _ from ga.cursor, pcA, if_neg na, BitVec.add_assoc]
      rfl
    have siteB : v.pc = base + 160#64 + 148#64 := by
      rw [show v.pc = _ from gb.cursor, pcB, if_neg nb, BitVec.add_assoc]
      rfl
    have gateSP := ga.stack.trans (matchSP.trans gb.stack.symm)
    obtain ⟨_, callA, callB, callCount⟩ := fullCall_trace siteA siteB
      (prefixA.keepsCode textA) (prefixB.keepsCode textB) (ga.status.trans liveS) (gb.status.trans liveT) gateSP
    let x := updateBlockEntry s
    let y := updateBlockEntry t
    have xa := fullCall_effect u
    have yb := fullCall_effect v
    have pcX : x.pc = base + 624#64 := by rw [show x.pc = _ from xa.target, siteA, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have pcY : y.pc = base + 624#64 := by rw [show y.pc = _ from yb.target, siteB, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have txtX : (blockProgram (base + 624#64)).CodeLoaded x.mem := by
      rw [show x.mem = _ from xa.memory, show u.mem = _ from ga.memory]
      exact blockTextA
    have txtY : (blockProgram (base + 624#64)).CodeLoaded y.mem := by
      rw [show y.mem = _ from yb.memory, show v.mem = _ from gb.memory]
      exact blockTextB
    have shared : BlockPublic x y := ⟨pcX.trans pcY.symm, xa.stack.trans (gateSP.trans yb.stack.symm),
      xa.source.trans (ga.source.trans (input.trans (gb.source.symm.trans yb.source.symm))),
      xa.hash.trans (ga.context.trans (hash.trans (gb.context.symm.trans yb.hash.symm)))⟩
    have link := xa.link.trans ((congrArg (fun p : Word => p + 16#64) (siteA.trans siteB.symm)).trans yb.link.symm)
    obtain ⟨_, _, coreA, coreB, forms, bound⟩ := runCompressor_tracePublic left right lengths readyA.fits
      (readyA.compression empty) (readyB.compression nonemptyB) pcX pcY txtX txtY
      (xa.status.trans (ga.status.trans liveS)) (yb.status.trans (gb.status.trans liveT)) shared link
      (xa.count.trans (ga.count.trans readyA.count)) (yb.count.trans (gb.count.trans readyB.count))
    have pathA := (prefixA.append callA).append (LinkedReplay.from coreA (localLinkedForms forms))
    have pathB := (prefixB.append callB).append (LinkedReplay.from coreB (localLinkedForms forms))
    rw [updateAfterBlocks, updateAfterBlocks, if_neg (by simpa [List.isEmpty_iff] using empty),
      if_neg (by simpa [List.isEmpty_iff] using nonemptyB)]
    refine ⟨_, pathA, pathB, ?_⟩
    simp only [List.length_append, gateA.event_count, callCount]
    have : updateShortCode.length = 2 := rfl
    omega


set_option maxRecDepth 8192 in
theorem callerBlocks_trace {base : Word} (a b : Invocation base)
    (sp : a.view.sp = b.view.sp) (input : a.view.readReg64 .x0 = b.view.readReg64 .x0)
    (offset : a.message.offset = b.message.offset) (size : a.message.bytes.size = b.message.bytes.size)
    (textA : (SeedRoutine.update.image (base + 160#64)).CodeLoaded a.blockFront.mem)
    (textB : (SeedRoutine.update.image (base + 160#64)).CodeLoaded b.blockFront.mem) :
    let left := Crypto.Reference.SHA512Digest.messageBlocks a.message.bytes.data
    let right := Crypto.Reference.SHA512Digest.messageBlocks b.message.bytes.data
    ∃ es, LinkedReplay a.blockFront es (updateAfterBlocks left a.blockFront) ∧
      LinkedReplay b.blockFront es (updateAfterBlocks right b.blockFront) ∧ es.length ≤ 16000 * left.length + 16 := by
  let left := Crypto.Reference.SHA512Digest.messageBlocks a.message.bytes.data
  let right := Crypto.Reference.SHA512Digest.messageBlocks b.message.bytes.data
  let s := a.blockFront
  let t := b.blockFront
  have pa := callerBlockSite a
  have pb := callerBlockSite b
  have lengths : left.length = right.length := by
    unfold left right
    rw [Crypto.Reference.SHA512Digest.messageBlocks_length, Crypto.Reference.SHA512Digest.messageBlocks_length]
    exact congrArg (fun n : Nat => n / 128) size
  have count : s.readReg64 .x21 = t.readReg64 .x21 :=
    pa.length.trans ((congrArg (BitVec.ofNat 64) size).trans pb.length.symm)
  have matchedSP : s.sp = t.sp :=
    pa.stack.trans ((congrArg (fun p : Word => p - 400#64) sp).trans pb.stack.symm)
  have hash : s.readReg64 .x19 = t.readReg64 .x19 :=
    pa.context.trans ((congrArg (fun p : Word => p - 304#64) sp).trans pb.context.symm)
  have source : s.readReg64 .x20 = t.readReg64 .x20 := by
    rw [show s.readReg64 .x20 = _ from pa.source, show t.readReg64 .x20 = _ from pb.source, input, offset]
  exact updateBlocks_trace left right (callerUpdateBlocks a) (callerUpdateBlocks b) lengths matchedSP source hash count
    pa.cursor pb.cursor pa.live pb.live textA textB (callerCompressorMemory a).text (callerCompressorMemory b).text

end Crypto.SHA512OneShot.ARM64
