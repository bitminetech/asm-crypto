import Proofs.Ed25519PublicKey.X86PublicKeySave
import Proofs.Ed25519PublicKey.X86PointCallerTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess SeedCallView)

private theorem fetchParent (windows : Bool) (base : Val) (s : Cpu) :
    Crypto.X86_64.FieldReplay.fetch Crypto.SHA512Block.X86_64.seedDecode publicKeyImage base s =
      routineFetch windows base .publicKey s := by
  cases windows <;> simp [routineFetch, imageBase, x86Profile, routineExtent]

private theorem parentFragment {windows base a b s t code}
    (first : PublicAccess base a s code) (second : PublicAccess base b t code)
    (same : observeScalarCode code s = observeScalarCode code t) :
    ∃ es, LinkedReplay windows base a s es (run code s) ∧ LinkedReplay windows base b t es (run code t) ∧ es.length = code.length :=
  ⟨_, LinkedReplay.fromScalar (routine := .publicKey) (fetchParent windows base) (scalarAccessTrace first),
    same.symm ▸ LinkedReplay.fromScalar (routine := .publicKey) (fetchParent windows base) (scalarAccessTrace second), (scalarAccessTrace first).event_count⟩

private theorem parentCall {windows base a b s t disp}
    (first : SeedCallView publicKeyImage base a s (step (seedCall disp) s) disp)
    (second : SeedCallView publicKeyImage base b t (step (seedCall disp) t) disp)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ es, LinkedReplay windows base a s es (step (seedCall disp) s) ∧
      LinkedReplay windows base b t es (step (seedCall disp) t) ∧ es.length = 1 := by
  have events : ([(s.rip, seedCall disp, seedCallAccess s)] : List Event) =
      [(t.rip, seedCall disp, seedCallAccess t)] := by simp only [pc, seedCallAccess, sp]
  have fromS : LinkedReplay windows base a s _ (step (seedCall disp) s) :=
    .step .publicKey ((fetchParent windows base s) ▸ first.fetched) (.direct disp first.live) first.grant (.nil _)
  have fromT : LinkedReplay windows base b t _ (step (seedCall disp) t) :=
    .step .publicKey ((fetchParent windows base t) ▸ second.fetched) (.direct disp second.live) second.grant (.nil _)
  exact ⟨_, fromS, events.symm ▸ fromT, rfl⟩

private theorem expandSetupTrace {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observeScalarCode publicKeyExpandArgs s = observeScalarCode publicKeyExpandArgs t := by
  simp (config := {decide := true}) [observeScalarCode, publicKeyExpandArgs,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Crypto.Poly1305.X86_64.step_mov, ls, lt,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.writeView_q, Value.trunc_q, pc]

private theorem expandSetupStack (s : Cpu) (live : s.ms = none) :
    (run publicKeyExpandArgs s).regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [run, publicKeyExpandArgs, Crypto.Poly1305.X86_64.step_mov,
    step_lea, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, Ea.offset, Regs.get_set_ne]

set_option maxRecDepth 8192 in
theorem publicKey_expandCall_linkedTracePublic_count {windows base a b s t}
    (first : PublicKeyPlacement windows base a s) (second : PublicKeyPlacement windows base b t)
    (entryS : s.rip = base) (entryT : t.rip = base) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (canon : canonical (base + 1040#64) = true) :
    ∃ es, LinkedReplay windows base a s es (publicExpandEntry s) ∧
      LinkedReplay windows base b t es (publicExpandEntry t) ∧ es.length ≤ 32 := by
  obtain ⟨_, saveS, saveT, saveCount⟩ := parentFragment first.save second.save
    (callerEnter_tracePublic 200 7 (entryS.trans entryT.symm) stack liveS liveT)
  have cursorS := publicKey_entryCursor base s entryS liveS canon
  have cursorT := publicKey_entryCursor base t entryT liveT canon
  obtain ⟨_, setupS, setupT, setupCount⟩ := parentFragment first.expandArgs second.expandArgs
    (expandSetupTrace (cursorS.1.trans cursorT.1.symm) cursorS.2.1 cursorT.2.1)
  have saveSP (u : Cpu) (live : u.ms = none) :
      (publicSaved u).regs.get .rsp = u.regs.get .rsp - 248#64 := by
    rw [(publicKeySaved_effect u live).2.2.1, Regs.get_set_same]
  have stackS := (expandSetupStack (publicSaved s) cursorS.2.1).trans (saveSP s liveS)
  have stackT := (expandSetupStack (publicSaved t) cursorT.2.1).trans (saveSP t liveT)
  have sameSP : (publicExpandReady s).regs.get .rsp = (publicExpandReady t).regs.get .rsp :=
    stackS.trans ((congrArg (· - 248#64) stack).trans stackT.symm)
  obtain ⟨_, callS, callT, callCount⟩ := parentCall (publicKey_replays first).expandCall
    (publicKey_replays second).expandCall (cursorS.2.2.1.trans cursorT.2.2.1.symm) sameSP
  exact ⟨_, (saveS.append setupS).append callS, (saveT.append setupT).append callT,
    by simp only [List.length_append, saveCount, setupCount, callCount]; decide +kernel⟩

private theorem multiplySetup {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    observeScalarCode publicKeyMultiplyArgs s = observeScalarCode publicKeyMultiplyArgs t ∧
    (run publicKeyMultiplyArgs s).rip = (run publicKeyMultiplyArgs t).rip := by
  simp (config := {decide := true}) [observeScalarCode, publicKeyMultiplyArgs, run,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, step, Cpu.stopped, ls, lt, Cpu.setRip, Cpu.setReg, pc]

private theorem encodeSetup {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    observeScalarCode publicKeyEncodeArgs s = observeScalarCode publicKeyEncodeArgs t ∧
    (run publicKeyEncodeArgs s).rip = (run publicKeyEncodeArgs t).rip := by
  simp (config := {decide := true}) [observeScalarCode, publicKeyEncodeArgs, run,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Crypto.Poly1305.X86_64.step_mov, step_lea, ls, lt, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, pc]

private theorem callStackMatch {s t : Cpu} {base a b disp} {rootS rootT : Cpu}
    (first : SeedCallView publicKeyImage base a s (step (seedCall disp) s) disp)
    (second : SeedCallView publicKeyImage base b t (step (seedCall disp) t) disp)
    (sp : rootS.regs.get .rsp = rootT.regs.get .rsp)
    (viewS : (step (seedCall disp) s).regs.get .rsp = rootS.regs.get .rsp - 8#64)
    (viewT : (step (seedCall disp) t).regs.get .rsp = rootT.regs.get .rsp - 8#64) :
    s.regs.get .rsp = t.regs.get .rsp := by
  apply (BitVec.add_left_inj (-8#64)).mp
  simpa only [BitVec.sub_eq_add_neg] using
    first.stack.symm.trans (viewS.trans ((congrArg (· - 8#64) sp).trans (viewT.symm.trans second.stack)))

set_option maxRecDepth 8192 in
theorem publicKey_multiplyCall_linkedTracePublic_count {windows base a b s t}
    (first : PublicKeyPlacement windows base a s) (second : PublicKeyPlacement windows base b t)
    (pc : (publicExpanded windows s).rip = (publicExpanded windows t).rip)
    (sp : (publicExpanded windows s).regs.get .rsp = (publicExpanded windows t).regs.get .rsp)
    (ls : (publicExpanded windows s).ms = none) (lt : (publicExpanded windows t).ms = none) :
    ∃ es, LinkedReplay windows base a (publicExpanded windows s) es (publicMultiplyEntry windows s) ∧
      LinkedReplay windows base b (publicExpanded windows t) es (publicMultiplyEntry windows t) ∧ es.length ≤ 32 := by
  have same := multiplySetup pc ls lt
  obtain ⟨_, setupS, setupT, setupCount⟩ := parentFragment first.multiplyArgs second.multiplyArgs same.1
  have callS := (publicKey_replays first).multiplyCall
  have callT := (publicKey_replays second).multiplyCall
  have stackS := (publicKeyMultiply_arguments first ls).2.2.2.2
  have stackT := (publicKeyMultiply_arguments second lt).2.2.2.2
  obtain ⟨_, jumpS, jumpT, jumpCount⟩ := parentCall callS callT same.2 (callStackMatch callS callT sp stackS stackT)
  exact ⟨_, setupS.append jumpS, setupT.append jumpT,
    by simp only [List.length_append, setupCount, jumpCount]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem publicKey_encodeCall_linkedTracePublic_count {windows base a b s t}
    (first : PublicKeyPlacement windows base a s) (second : PublicKeyPlacement windows base b t)
    (pc : (publicMultiplied windows s).rip = (publicMultiplied windows t).rip)
    (sp : (publicMultiplied windows s).regs.get .rsp = (publicMultiplied windows t).regs.get .rsp)
    (ls : (publicMultiplied windows s).ms = none) (lt : (publicMultiplied windows t).ms = none) :
    ∃ es, LinkedReplay windows base a (publicMultiplied windows s) es (publicEncodeEntry windows s) ∧
      LinkedReplay windows base b (publicMultiplied windows t) es (publicEncodeEntry windows t) ∧ es.length ≤ 32 := by
  have same := encodeSetup pc ls lt
  obtain ⟨_, setupS, setupT, setupCount⟩ := parentFragment first.encodeArgs second.encodeArgs same.1
  have callS := (publicKey_replays first).encodeCall
  have callT := (publicKey_replays second).encodeCall
  have stackS := (publicKeyEncode_arguments first ls).2.2.1
  have stackT := (publicKeyEncode_arguments second lt).2.2.1
  obtain ⟨_, jumpS, jumpT, jumpCount⟩ := parentCall callS callT same.2 (callStackMatch callS callT sp stackS stackT)
  exact ⟨_, setupS.append jumpS, setupT.append jumpT,
    by simp only [List.length_append, setupCount, jumpCount]; decide +kernel⟩

private theorem returnSetup {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    observeScalarCode publicKeyRestore s = observeScalarCode publicKeyRestore t := by
  let status : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩
  have shape (u : Cpu) (live : u.ms = none) :
      step status u = {u with regs := u.regs.set .rax 0#64, rip := u.rip + 5#64} := by
    simp [status, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Value.writeView, Size.mask]
  have atPC : (step status s).rip = (step status t).rip := by rw [shape s ls, shape t lt]; exact congrArg (· + 5#64) pc
  have atSP : (step status s).regs.get .rsp = (step status t).regs.get .rsp := by
    rw [shape s ls, shape t lt]
    simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)] using sp
  have liveS : (step status s).ms = none := by rw [shape s ls]; exact ls
  have liveT : (step status t).ms = none := by rw [shape t lt]; exact lt
  have tail := callerReturn_tracePublic 200 7 atPC atSP liveS liveT
  change (s.rip, status, []) :: _ = (t.rip, status, []) :: _
  exact congrArg₂ List.cons (by rw [pc]) tail

theorem publicKey_return_linkedTracePublic_count {windows base a b s t}
    (first : PublicKeyPlacement windows base a s) (second : PublicKeyPlacement windows base b t)
    (pc : (publicEncoded windows base s).rip = (publicEncoded windows base t).rip)
    (sp : (publicEncoded windows base s).regs.get .rsp = (publicEncoded windows base t).regs.get .rsp)
    (ls : (publicEncoded windows base s).ms = none) (lt : (publicEncoded windows base t).ms = none) :
    ∃ es, LinkedReplay windows base a (publicEncoded windows base s) es (publicKeyReturned windows base s) ∧
      LinkedReplay windows base b (publicEncoded windows base t) es (publicKeyReturned windows base t) ∧ es.length ≤ 32 := by
  obtain ⟨es, ps, pt, count⟩ := parentFragment first.restore second.restore (returnSetup pc sp ls lt)
  exact ⟨es, ps, pt, count.le.trans (by decide +kernel)⟩

set_option maxRecDepth 8192 in
theorem publicKey_expandCall_linkedTracePublic {windows base a b s t}
    (first : PublicKeyPlacement windows base a s) (second : PublicKeyPlacement windows base b t)
    (entryS : s.rip = base) (entryT : t.rip = base) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (canon : canonical (base + 1040#64) = true) :
    ∃ es, LinkedReplay windows base a s es (publicExpandEntry s) ∧
      LinkedReplay windows base b t es (publicExpandEntry t) := by
  obtain ⟨events, ps, pt, _⟩ := publicKey_expandCall_linkedTracePublic_count first second entryS entryT stack liveS liveT canon
  exact ⟨events, ps, pt⟩

set_option maxRecDepth 8192 in
theorem publicKey_multiplyCall_linkedTracePublic {windows base a b s t}
    (first : PublicKeyPlacement windows base a s) (second : PublicKeyPlacement windows base b t)
    (pc : (publicExpanded windows s).rip = (publicExpanded windows t).rip)
    (sp : (publicExpanded windows s).regs.get .rsp = (publicExpanded windows t).regs.get .rsp)
    (ls : (publicExpanded windows s).ms = none) (lt : (publicExpanded windows t).ms = none) :
    ∃ es, LinkedReplay windows base a (publicExpanded windows s) es (publicMultiplyEntry windows s) ∧
      LinkedReplay windows base b (publicExpanded windows t) es (publicMultiplyEntry windows t) := by
  obtain ⟨events, ps, pt, _⟩ := publicKey_multiplyCall_linkedTracePublic_count first second pc sp ls lt
  exact ⟨events, ps, pt⟩

set_option maxRecDepth 8192 in
theorem publicKey_encodeCall_linkedTracePublic {windows base a b s t}
    (first : PublicKeyPlacement windows base a s) (second : PublicKeyPlacement windows base b t)
    (pc : (publicMultiplied windows s).rip = (publicMultiplied windows t).rip)
    (sp : (publicMultiplied windows s).regs.get .rsp = (publicMultiplied windows t).regs.get .rsp)
    (ls : (publicMultiplied windows s).ms = none) (lt : (publicMultiplied windows t).ms = none) :
    ∃ es, LinkedReplay windows base a (publicMultiplied windows s) es (publicEncodeEntry windows s) ∧
      LinkedReplay windows base b (publicMultiplied windows t) es (publicEncodeEntry windows t) := by
  obtain ⟨events, ps, pt, _⟩ := publicKey_encodeCall_linkedTracePublic_count first second pc sp ls lt
  exact ⟨events, ps, pt⟩

set_option maxRecDepth 8192 in
theorem publicKey_return_linkedTracePublic {windows base a b s t}
    (first : PublicKeyPlacement windows base a s) (second : PublicKeyPlacement windows base b t)
    (pc : (publicEncoded windows base s).rip = (publicEncoded windows base t).rip)
    (sp : (publicEncoded windows base s).regs.get .rsp = (publicEncoded windows base t).regs.get .rsp)
    (ls : (publicEncoded windows base s).ms = none) (lt : (publicEncoded windows base t).ms = none) :
    ∃ es, LinkedReplay windows base a (publicEncoded windows base s) es (publicKeyReturned windows base s) ∧
      LinkedReplay windows base b (publicEncoded windows base t) es (publicKeyReturned windows base t) := by
  obtain ⟨events, ps, pt, _⟩ := publicKey_return_linkedTracePublic_count first second pc sp ls lt
  exact ⟨events, ps, pt⟩

end Crypto.Ed25519.PublicKey.X86_64
