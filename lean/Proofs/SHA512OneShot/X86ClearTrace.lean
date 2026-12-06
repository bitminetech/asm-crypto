import Proofs.SHA512OneShot.X86FinalClear
import Proofs.SHA512OneShot.X86ZeroPadTrace

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants fragmentDataGrants_fromObservations
  fragmentPlacement_fromText fragment_keepsText)

private def clearEvents (pc buffer index : Val) : List Crypto.X86_64.Event :=
  [(pc, clearWord[0]!, [⟨true, buffer + index, 8⟩]), (pc + 8#64, clearWord[1]!, []),
    (pc + 12#64, clearWord[2]!, []), (pc + 16#64, clearWord[3]!, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem clear_observed (s : Cpu) (live : s.ms = none) :
    blockObservation clearWord s = clearEvents s.rip (s.regs.get .r12) (s.regs.get .rcx) := by
  simp (config := {decide := true}) [blockObservation, clearWord, clearWordBody, clearBranch, clearEvents, bufferIndex,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, Scale.toVal, BitVec.add_assoc]

structure ClearMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  pc : s.rip = base + 91#64
  live : s.ms = none
  index : s.regs.get .rcx = 0#64
  write : ∀ j < 112, canonical (s.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .r12 + BitVec.ofNat 64 j)

private theorem ClearMemory.canonical {base auth s} (entry : ClearMemory base auth s) : canonical s.rip = true := by
  rw [entry.pc]
  exact (entry.code.code 91 (by decide +kernel)).1

set_option maxRecDepth 8192 in
private theorem clearPlacement {base auth s} (entry : ClearMemory base auth s)
    (i : Fin 14) (text : loaded finalImage base (clearPrefix s i)) :
    FinalAccess base auth (clearPrefix s i) clearWord := by
  let start := clearPrefix s i
  have view := clearPrefix_effect s entry.index entry.live entry.canonical i (by omega)
  have pc : start.rip = base + 91#64 := by
    rw [show start.rip = _ from view.cursor, if_neg (by omega : i.val ≠ 14), BitVec.add_zero, entry.pc]
  have pos : canonical start.rip = true := by
    rw [pc, ← entry.pc]
    exact entry.canonical
  have data : observedDataGrants auth clearWord start := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [clearWord, clearWordBody, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation clearWord start).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [clear_observed start view.live] at listed
      change a ∈ [⟨true, start.regs.get .r12 + start.regs.get .rcx, 8⟩] at listed
      rw [List.mem_singleton] at listed
      subst a
      obtain ⟨j, fit, rfl⟩ := byte
      change j < 8 at fit
      rw [show start.regs.get .r12 = _ from view.regs .r12 (by decide),
        show start.regs.get .rcx = _ from view.index, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.write (8 * i.val + j) (by omega)
  exact fragmentPlacement_fromText (off := 91) (by decide +kernel) pc text entry.code data
    (clearWord_effect start i view.live view.index pos).live

set_option maxRecDepth 8192 in
private theorem clearText {base auth s} (entry : ClearMemory base auth s)
    (n : Nat) (fit : n ≤ 14) : loaded finalImage base (clearPrefix s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    exact fragment_keepsText (clearPlacement entry ⟨n, by omega⟩ before) entry.code before

set_option maxRecDepth 8192 in
theorem clearPrefix_matched {base a b s t} (left : ClearMemory base a s) (right : ClearMemory base b t)
    (buffer : s.regs.get .r12 = t.regs.get .r12) (n : Nat) (fit : n ≤ 14) :
    ∃ code es, MachineSeedReplay seedDecode finalImage base a s code es (clearPrefix s n) ∧
      MachineSeedReplay seedDecode finalImage base b t code es (clearPrefix t n) ∧ es.length = 4 * n := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, rfl⟩
  | succ n ih =>
    obtain ⟨_, _, p, q, count⟩ := ih (by omega)
    have u := clearPrefix_effect s left.index left.live left.canonical n (by omega)
    have v := clearPrefix_effect t right.index right.live right.canonical n (by omega)
    have observed : blockObservation clearWord (clearPrefix s n) = blockObservation clearWord (clearPrefix t n) := by
      rw [clear_observed _ u.live, clear_observed _ v.live, u.cursor, v.cursor, left.pc, right.pc,
        u.regs .r12 (by decide), v.regs .r12 (by decide), buffer, u.index, v.index]
    obtain ⟨_, p', q'⟩ := seedReplay_matched
      (clearPlacement left ⟨n, by omega⟩ (clearText left n (by omega)))
      (clearPlacement right ⟨n, by omega⟩ (clearText right n (by omega))) observed
    exact ⟨_, _, seedReplay_append p p', seedReplay_append q q', by
      rw [List.length_append, count, p'.event_count]; rfl⟩

end Crypto.SHA512OneShot.X86_64
