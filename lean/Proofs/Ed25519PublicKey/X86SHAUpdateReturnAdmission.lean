import Proofs.Ed25519PublicKey.X86CallerSHACopyAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot pop_step
  restoredState readyReturn return_run releaseFrame release_step)

theorem popAccesses {s : Cpu} {auth : Authority} (slots : List (GPR × Nat))
    (live : s.ms = none) (safe : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (grant : ∀ j < 8 * (slots.length + 1), canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp + BitVec.ofNat 64 j)) :
    observedDataGrants auth (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  induction slots generalizing s with
  | nil =>
    refine ⟨⟨[⟨false, s.regs.get .rsp, 8⟩], rfl, ?_⟩, trivial⟩
    intro a present p ⟨j, fit, pos⟩
    rw [List.mem_singleton] at present
    subst a
    subst p
    exact grant j (by simpa using fit)
  | cons slot rest ih =>
    refine ⟨⟨[⟨false, s.regs.get .rsp, 8⟩], rfl, ?_⟩, ?_⟩
    · intro a present p ⟨j, fit, pos⟩
      rw [List.mem_singleton] at present
      subst a
      subst p
      exact grant j (by
        change j < 8 at fit
        simp only [List.length_cons]
        omega)
    · rw [pop_step _ _ live]
      apply ih (s := restoreSlot s slot) live (fun item present => safe item (List.mem_cons_of_mem _ present))
      intro j fit
      have same : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
        simp only [restoreSlot, Regs.get_set_ne _ _ _ _ (safe slot (by simp)), Regs.get_set_same]
      rw [same, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact grant (8 + j) (by simp only [List.length_cons]; omega)

theorem restored_live (s : Cpu) (frame : Val) (len : Nat) :
    (restoredState s frame len).ms = s.ms := by
  have saved (slots : List (GPR × Nat)) (u : Cpu) :
      (slots.foldl restoreSlot u).ms = u.ms := by
    induction slots generalizing u with
    | nil => rfl
    | cons slot rest ih =>
      rw [List.foldl_cons, ih]
      rfl
  simp only [restoredState, readyReturn, saved, releaseFrame]

structure SHAUpdateReturnMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = base + 189#64
  text : loaded updateImage base s
  code : CodeAuthority updateImage base auth
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + 56#64)) = true
  stack : ∀ j < 56, canonical (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedUpdate_returnFromMemory {base auth s} (entry : SHAUpdateReturnMemory base auth s) :
    UpdateAccess base auth s updateRestoreCode := by
  let zero : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩
  let status := step zero s
  have control : status.ms = none ∧ status.regs.get .rsp = s.regs.get .rsp ∧ status.mem = s.mem := by
    simp (config := {decide := true}) [status, zero, step, Cpu.stopped, entry.live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Regs.get_set_ne]
  have released : (releaseFrame status 8#64 4).regs.get .rsp = s.regs.get .rsp + 8#64 := by
    simp only [releaseFrame, Regs.get_set_same, control.2.1]
  have grants : observedDataGrants auth updateRestoreCode s := by
    change observedDataGrants auth (zero :: returnCode 8#64 4) s
    refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ?_⟩
    rw [show step _ status = _ from release_step status 8#64 4 control.1]
    apply popAccesses (s := releaseFrame status 8#64 4) returnSlots control.1
      (by intro slot h; simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    rw [released]
    exact entry.stack j fit
  have finished : (run updateRestoreCode s).ms = none := by
    change (run (returnCode 8#64 4) status).ms = none
    have target : canonical (status.mem.readSize .q (status.regs.get .rsp + 8#64 + 48#64)) = true := by
      rw [control.2.1, control.2.2, BitVec.add_assoc]
      exact entry.link
    exact (congrArg Cpu.ms (return_run status 8#64 4 control.1 target)).trans
      ((restored_live status 8#64 4).trans control.1)
  exact fragmentPlacement_fromText (off := 189) (by decide +kernel) entry.pc entry.text entry.code grants finished

end Crypto.Ed25519.PublicKey.X86_64
