import Proofs.Ed25519PublicKey.X86PublicKeyCallArgs

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerStack entered_caller_state caller_enter_execution)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory)

set_option maxRecDepth 8192 in
theorem publicKeySaved_effect (s : Cpu) (live : s.ms = none) :
    (publicSaved s).ms = none ∧ (publicSaved s).rip = s.rip + 17#64 ∧
    (publicSaved s).regs = s.regs.set .rsp (s.regs.get .rsp - 248#64) ∧
    (publicSaved s).mem = pushedMemory s 6 := by
  have effect : publicSaved s = Crypto.Poly1305.X86_64.enteredCaller s 200#64 7 :=
    caller_enter_execution s 200#64 7 live
  rw [effect]
  obtain ⟨running, pointer, regs, cells⟩ := entered_caller_state s 200#64 7
  have stack : callerStack s 200#64 = s.regs.get .rsp - 248#64 := by
    unfold callerStack
    rw [BitVec.sub_sub]
    rfl
  exact ⟨running.trans live, pointer, regs.trans (congrArg (s.regs.set .rsp) stack), cells⟩

theorem publicKeySavedFrame_of_preservation (s ready : Cpu) (live : s.ms = none) (readyLive : ready.ms = none)
    (sp : ready.regs.get .rsp = (publicSaved s).regs.get .rsp)
    (link : ready.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp))
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (preserved : ∀ i : Fin 6, ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (publicSaved s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i))) :
    PublicKeySavedFrame s ready := by
  obtain ⟨_, _, regs, cells⟩ := publicKeySaved_effect s live
  have stack : ready.regs.get .rsp = s.regs.get .rsp - 248#64 := by
    rw [sp, regs, Regs.get_set_same]
  have restoreBase : ready.regs.get .rsp + 200#64 = savedBase s := by
    rw [stack, savedBase, show 248#64 = 48#64 + 200#64 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  refine ⟨readyLive, stack, ?_, canonicalLink, ?_⟩
  · rwa [stack, BitVec.sub_add_cancel]
  · intro i
    rw [restoreBase]
    exact (preserved i).trans (by
      rw [cells, ← frame_saved_memory .entry s]
      exact frame_saved_word .entry s i)

private theorem expandCursor (s : Cpu) (live : s.ms = none) :
    let ready := run publicKeyExpandArgs s
    ready.rip = s.rip + 10#64 ∧ ready.ms = none := by
  simp (config := {decide := true}) [run, publicKeyExpandArgs, Crypto.Poly1305.X86_64.step_mov,
    step_lea, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, BitVec.add_assoc]

private theorem expandReadyCursor (s : Cpu) (live : (publicSaved s).ms = none) :
    (publicExpandReady s).rip = (publicSaved s).rip + 10#64 ∧ (publicExpandReady s).ms = none :=
  expandCursor (publicSaved s) live

private theorem expandCallCursor (s : Cpu) (live : (publicExpandReady s).ms = none)
    (canon : canonical ((publicExpandReady s).rip + 5#64 + publicExpandDisplacement) = true) :
    (publicExpandEntry s).rip = (publicExpandReady s).rip + 5#64 + publicExpandDisplacement ∧
      (publicExpandEntry s).ms = none := by
  unfold publicExpandEntry
  rw [show step (Crypto.SHA512Block.X86_64.seedCall publicExpandDisplacement) (publicExpandReady s) = _ from
    Crypto.HMACSHA256.X86_64.direct_call (publicExpandReady s) publicExpandDisplacement live canon]
  exact ⟨rfl, live⟩

attribute [local irreducible] publicSaved publicExpandReady publicExpandEntry

set_option maxRecDepth 8192 in
theorem publicKey_entryCursor (base : Val) (s : Cpu) (pc : s.rip = base) (live : s.ms = none)
    (canon : canonical (base + 1040#64) = true) :
    (publicSaved s).rip = base + 17#64 ∧ (publicSaved s).ms = none ∧
    (publicExpandReady s).rip = base + 27#64 ∧ (publicExpandReady s).ms = none ∧
    (publicExpandEntry s).rip = base + 1040#64 ∧ (publicExpandEntry s).ms = none := by
  obtain ⟨savedLive, savedPC, _, _⟩ := publicKeySaved_effect s live
  have saveCursor := savedPC.trans (congrArg (· + 17#64) pc)
  obtain ⟨readyPC, readyLive⟩ := expandReadyCursor s savedLive
  have readyCursor : (publicExpandReady s).rip = base + 27#64 := by
    rw [readyPC, saveCursor, BitVec.add_assoc]
    rfl
  have target : (publicExpandReady s).rip + 5#64 + publicExpandDisplacement = base + 1040#64 := by
    rw [readyCursor, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨entryPC, entryLive⟩ := expandCallCursor s readyLive (target.symm ▸ canon)
  exact ⟨saveCursor, savedLive, readyCursor, readyLive, entryPC.trans target, entryLive⟩

end Crypto.Ed25519.PublicKey.X86_64
