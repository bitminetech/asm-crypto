import Proofs.SHA512Blocks.ARM64OrdinaryWrapperCallsTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (restoreCode restore_code_events frameReturnEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Block.ARM64 (updateTailArgsCode seedStatusZero seedCopyTest seedCopyByte)
open Crypto.SHA512OneShot.ARM64 (copyBuffer_data copyPrefix_effect copyPrefix seedCopyCode)

private theorem tailArgsChecked : checkStraightLine update 180 updateTailArgsCode = true := by decide +kernel
private theorem updateStatusChecked : checkStraightLine update 208 seedStatusZero = true := by decide +kernel

private theorem copyCodeLength (n : Nat) : (seedCopyCode n).length = n * 5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have fixed : (seedCopyTest ++ seedCopyByte).length = 5 := rfl
    rw [seedCopyCode, List.length_append, ih, fixed]
    omega

theorem ordinaryUpdateLink {base : Word} (c : Invocation base) :
    (updateEntry c.view).readReg64 .lr = base + 60#64 := by
  have shape (s : Arm64.State) :
      (runDecoded [updateBranch] s).readReg64 .lr = (runDecoded [updateBranch] s).pc - 100#64 := by
    change s.pc + 4#64 = s.pc + 104#64 - 100#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have addr : (updateEntry c.view).readReg64 .lr = (updateEntry c.view).pc - 100#64 := shape _
  rw [addr, (ordinaryUpdateStage c).pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem ordinaryUpdateTail_trace {base : Word} (a b : Invocation base) (same : a.PubliclyAgrees b) :
    ∃ events, LinkedReplay a.updateTailSite events a.updatedState ∧
      LinkedReplay b.updateTailSite events b.updatedState ∧ events.length ≤ 700 := by
  let s := a.updateTailSite
  let t := b.updateTailSite
  let n := a.message.bytes.size % 128
  let x := ordinaryTailSite a
  let y := ordinaryTailSite b
  let left := ordinaryTailCopy a
  let right := ordinaryTailCopy b
  have size : a.message.bytes.size % 128 = b.message.bytes.size % 128 := congrArg (· % 128) same.length
  have slot (c : Invocation base) : c.updateTailSite.pc = base + 160#64 + 180#64 := by
    rw [BitVec.add_assoc]
    exact (ordinaryTailSite c).pc
  obtain ⟨_, _, startA, activeA⟩ := updateTailArguments s (slot a) x.text x.live
  obtain ⟨_, _, startB, activeB⟩ := updateTailArguments t (slot b) y.text y.live
  have stack := x.stack.trans ((congrArg (· - 416#64) same.stack).trans y.stack.symm)
  obtain ⟨es, argsA, argsB, argsStack, argsCount⟩ := publicArgs_trace tailArgsChecked (by decide +kernel) (by decide +kernel)
    (slot a) (slot b) x.text y.text activeA activeB stack
  have equalInput : (a.memory.payload a.message).base = (b.memory.payload b.message).base := by
    change a.view.readReg64 .x0 + BitVec.ofNat 64 a.message.offset =
      b.view.readReg64 .x0 + BitVec.ofNat 64 b.message.offset
    rw [same.descriptor, same.offset]
  have source := left.source.trans ((congrArg₂ (· + ·) equalInput
    (congrArg (fun size : Nat => BitVec.ofNat 64 (128 * (size / 128))) same.length)).trans right.source.symm)
  have target := left.target.trans ((congrArg (fun stack : Word => stack - 1056#64 + 824#64) same.stack).trans right.target.symm)
  have grantB : Crypto.SHA512OneShot.ARM64.CopyGrants b.tailStart n :=
    (congrArg (Crypto.SHA512OneShot.ARM64.CopyGrants b.tailStart) size).mpr right.grants
  have codeA := argsA.keepsCode x.text
  have codeB := argsB.keepsCode y.text
  obtain ⟨fs, moveA, moveB⟩ := updateTail_tracePublic n left.grants grantB startA startB codeA codeB activeA activeB argsStack source target
  have forms : (seedCopyCode n ++ seedCopyTest).all Crypto.Poly1305.ARM64.localInstruction = true := by
    simp only [List.all_append, Crypto.SHA512OneShot.ARM64.seedCopyCode_local, Bool.true_and]
    decide +kernel
  have loopA := LinkedReplay.from moveA (linkLocal forms)
  have loopB := LinkedReplay.from moveB (linkLocal forms)
  have pc (c : Invocation base) (copyPC : c.tailStart.pc = base + 160#64 + 188#64)
      (write : Crypto.SHA512OneShot.ARM64.CopyGrants c.tailStart n) :
      (updateCopied c.updateTailSite n).pc = base + 160#64 + 208#64 := by
    rw [show (updateCopied c.updateTailSite n).pc = _ from (copyBuffer_data c.tailStart n write).1, copyPC, BitVec.add_assoc]
    rfl
  have live (c : Invocation base) (write : Crypto.SHA512OneShot.ARM64.CopyGrants c.tailStart n)
      (start : c.tailStart.status = .Running) : (updateCopied c.updateTailSite n).status = .Running := by
    have body := copyPrefix_effect c.tailStart n write n (Nat.le_refl n)
    exact (Crypto.SHA512Block.ARM64.seedCopyTest_effect (copyPrefix c.tailStart n)).status.trans (body.status.trans start)
  have copiedStack (c : Invocation base) (write : Crypto.SHA512OneShot.ARM64.CopyGrants c.tailStart n) :
      (updateCopied c.updateTailSite n).sp = c.tailStart.sp := by
    have body := copyPrefix_effect c.tailStart n write n (Nat.le_refl n)
    exact (Crypto.SHA512Block.ARM64.seedCopyTest_effect (copyPrefix c.tailStart n)).stack.trans body.stack
  have sameCopy := (copiedStack a left.grants).trans (argsStack.trans (copiedStack b grantB).symm)
  obtain ⟨gs, zeroA, zeroB, zeroSP, zeroCount⟩ := publicArgs_trace updateStatusChecked (by decide +kernel) (by decide +kernel)
    (pc a startA left.grants) (pc b startB grantB) (loopA.keepsCode codeA) (loopB.keepsCode codeB)
    (live a left.grants activeA) (live b grantB activeB) sameCopy
  have ready (c : Invocation base) (done : (updateCopied c.updateTailSite n).pc = base + 160#64 + 208#64) :
      (updateReady c.updateTailSite n).pc = base + 160#64 + 212#64 := by
    change (updateCopied c.updateTailSite n).pc + 4#64 = _
    rw [done, BitVec.add_assoc]
    rfl
  have readyA := ready a (pc a startA left.grants)
  have readyB := ready b (pc b startB grantB)
  have restoreA := ordinaryUpdateTailGrants a
  have restoreB : UpdateTailGrants (updateEntry b.view) t n :=
    (congrArg (UpdateTailGrants (updateEntry b.view) t) size).mpr (ordinaryUpdateTailGrants b)
  have stackA : (updateReady s n).spAligned = true := beq_iff_eq.mpr
    ((congrArg (fun p : Word => p &&& 15#64 = 0#64) restoreA.stack).mpr restoreA.bottom)
  have stackB : (updateReady t n).spAligned = true := beq_iff_eq.mpr
    ((congrArg (fun p : Word => p &&& 15#64 = 0#64) restoreB.stack).mpr restoreB.bottom)
  have readA (i : Fin 12) : (updateReady s n).mem.canRead ((updateReady s n).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    (congrArg (fun p => (updateReady s n).mem.canRead (p + BitVec.ofNat 64 (8 * i.val)) 8 = true) restoreA.stack).mpr (restoreA.read i)
  have readB (i : Fin 12) : (updateReady t n).mem.canRead ((updateReady t n).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    (congrArg (fun p => (updateReady t n).mem.canRead (p + BitVec.ofNat 64 (8 * i.val)) 8 = true) restoreB.stack).mpr (restoreB.read i)
  have linkA : (updateReady s n).mem.read64 ((updateReady s n).sp + 8#64) = base + 60#64 :=
    (congrArg (fun p => (updateReady s n).mem.read64 (p + 8#64)) restoreA.stack).trans
      ((restoreA.words ⟨1, by decide⟩).trans (ordinaryUpdateLink a))
  have linkB : (updateReady t n).mem.read64 ((updateReady t n).sp + 8#64) = base + 60#64 :=
    (congrArg (fun p => (updateReady t n).mem.read64 (p + 8#64)) restoreB.stack).trans
      ((restoreB.words ⟨1, by decide⟩).trans (ordinaryUpdateLink b))
  have stepA := (restore_code_events (updateReady s n) 112#64 stackA readA).trans
    (congrArg (frameReturnEvents (updateReady s n).pc (updateReady s n).sp 112#64) linkA)
  have stepB := (restore_code_events (updateReady t n) 112#64 stackB readB).trans
    (congrArg (frameReturnEvents (updateReady t n).pc (updateReady t n).sp 112#64) linkB)
  have restoreSteps := stepA.trans
    ((congrArg₂ (fun here top => frameReturnEvents here top 112#64 (base + 60#64)) (readyA.trans readyB.symm) zeroSP).trans stepB.symm)
  have stateA : a.updatedState = updateReturned s n :=
    congrArg (fun count => updateReturned s (count % 128)) a.lengthValue
  have stateB : b.updatedState = updateReturned t n :=
    (congrArg (fun count => updateReturned t (count % 128)) b.lengthValue).trans (congrArg (updateReturned t) size.symm)
  have reachable (c : Invocation base) : c.updatedState.status = .Running :=
    (ordinaryUpdate_replays c).2.status.trans (ordinaryUpdateStage c).running
  obtain ⟨hs, closeA⟩ := fragment_replay update_frame.2 readyA (zeroA.keepsCode (loopA.keepsCode codeA))
    ((congrArg Arm64.State.status stateA).symm.trans (reachable a))
  obtain ⟨is, closeB⟩ := fragment_replay update_frame.2 readyB (zeroB.keepsCode (loopB.keepsCode codeB))
    ((congrArg Arm64.State.status stateB).symm.trans (reachable b))
  have matchTail := closeA.decoded_events.trans (restoreSteps.trans closeB.decoded_events.symm)
  have saved := linkLocal (checkStraightLine_permitted update_frame.2)
  refine ⟨_, (congrArg (LinkedReplay s _) stateA).mpr (((argsA.append loopA).append zeroA).append (LinkedReplay.from closeA saved)),
    (congrArg (LinkedReplay t _) stateB).mpr
      (((argsB.append loopB).append zeroB).append (matchTail.symm ▸ LinkedReplay.from closeB saved)), ?_⟩
  simp only [List.length_append, argsCount, zeroCount, moveA.event_count, closeA.event_count, copyCodeLength]
  have small : n < 128 := Nat.mod_lt _ (by decide)
  have fixed : updateTailArgsCode.length + seedCopyTest.length + seedStatusZero.length + (restoreCode 112#64).length ≤ 20 :=
    by decide +kernel
  omega

end Crypto.SHA512Blocks.ARM64.Caller
