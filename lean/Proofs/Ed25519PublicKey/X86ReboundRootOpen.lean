import Proofs.Ed25519PublicKey.X86ReboundEntry
import Proofs.Ed25519PublicKey.X86PointCallerTrace

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess SeedCallView)

private theorem fetchParent (windows : Bool) (base : Val) (s : Cpu) :
    Crypto.X86_64.FieldReplay.fetch Crypto.SHA512Block.X86_64.seedDecode publicKeyImage base s =
      routineFetch windows base .publicKey s := by
  change _ = Crypto.X86_64.FieldReplay.fetch _ _ _ _
  cases windows <;> simp [imageBase, x86Profile, routineExtent]

theorem rootScalar {windows base authority s out code events}
    (path : Crypto.X86_64.FieldReplay.Replay Crypto.SHA512Block.X86_64.seedDecode publicKeyImage base authority s code events out) :
    Replay windows base authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live found form observed grants tail ih =>
    exact .step .publicKey ((fetchParent windows base _).symm.trans found) (.scalar live form observed) grants ih

private theorem parentFragment {windows base a b s t code}
    (first : PublicAccess base a s code) (second : PublicAccess base b t code)
    (same : observeScalarCode code s = observeScalarCode code t) :
    ∃ es, Replay windows base a s es (run code s) ∧ Replay windows base b t es (run code t) ∧ es.length = code.length :=
  ⟨_, rootScalar (scalarAccessTrace first),
    same.symm ▸ rootScalar (scalarAccessTrace second), (scalarAccessTrace first).event_count⟩

private theorem parentCall {windows base a b s t disp}
    (first : SeedCallView publicKeyImage base a s (step (seedCall disp) s) disp)
    (second : SeedCallView publicKeyImage base b t (step (seedCall disp) t) disp)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ es, Replay windows base a s es (step (seedCall disp) s) ∧
      Replay windows base b t es (step (seedCall disp) t) ∧ es.length = 1 := by
  have events : ([(s.rip, seedCall disp, seedCallAccess s)] : List Event) =
      [(t.rip, seedCall disp, seedCallAccess t)] := by simp only [pc, seedCallAccess, sp]
  have fromS : Replay windows base a s _ (step (seedCall disp) s) :=
    .step .publicKey ((fetchParent windows base s) ▸ first.fetched) (.direct disp first.live) first.grant (.nil _)
  have fromT : Replay windows base b t _ (step (seedCall disp) t) :=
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
theorem reboundRootExpand_matchedEntry {windows base a b s t}
    (first : PublicKeyEntryMemory base a s) (second : PublicKeyEntryMemory base b t)
    (entryS : s.rip = base) (entryT : t.rip = base) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (canon : canonical (base + 1040#64) = true) :
    ∃ es, Replay windows base a s es (publicExpandEntry s) ∧
      Replay windows base b t es (publicExpandEntry t) ∧ es.length ≤ 32 := by
  obtain ⟨_, saveS, saveT, saveCount⟩ := parentFragment (publicKeySave_fromEntry first) (publicKeySave_fromEntry second)
    (callerEnter_tracePublic 200 7 (entryS.trans entryT.symm) stack liveS liveT)
  have cursorS := publicKey_entryCursor base s entryS liveS canon
  have cursorT := publicKey_entryCursor base t entryT liveT canon
  obtain ⟨_, setupS, setupT, setupCount⟩ := parentFragment (publicKeyExpandArgs_fromEntry first) (publicKeyExpandArgs_fromEntry second)
    (expandSetupTrace (cursorS.1.trans cursorT.1.symm) cursorS.2.1 cursorT.2.1)
  have saveSP (u : Cpu) (live : u.ms = none) :
      (publicSaved u).regs.get .rsp = u.regs.get .rsp - 248#64 := by
    rw [(publicKeySaved_effect u live).2.2.1, Regs.get_set_same]
  have stackS := (expandSetupStack (publicSaved s) cursorS.2.1).trans (saveSP s liveS)
  have stackT := (expandSetupStack (publicSaved t) cursorT.2.1).trans (saveSP t liveT)
  have sameSP : (publicExpandReady s).regs.get .rsp = (publicExpandReady t).regs.get .rsp :=
    stackS.trans ((congrArg (· - 248#64) stack).trans stackT.symm)
  have viewS := Crypto.SHA512Block.X86_64.seedCall_replays publicKeyImage base a _ _ _ (by decide)
    publicKey_decodes.2.2.1 (publicKeyExpandCall_fromEntry first)
  have viewT := Crypto.SHA512Block.X86_64.seedCall_replays publicKeyImage base b _ _ _ (by decide)
    publicKey_decodes.2.2.1 (publicKeyExpandCall_fromEntry second)
  obtain ⟨_, callS, callT, callCount⟩ := parentCall viewS viewT
    (cursorS.2.2.1.trans cursorT.2.2.1.symm) sameSP
  exact ⟨_, (saveS.append setupS).append callS, (saveT.append setupT).append callT,
    by simp only [List.length_append, saveCount, setupCount, callCount]; decide +kernel⟩

end Crypto.Ed25519.PublicKey.X86_64.Rebound
