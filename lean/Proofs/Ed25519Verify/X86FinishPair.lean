import Proofs.Ed25519Verify.X86Finish
import Proofs.Ed25519Verify.X86EarlyPair

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Native (Replay)

theorem blockObservation_join (front back : List Instr) (s : Cpu) :
    blockObservation (front ++ back) s = blockObservation front s ++ blockObservation back (execute front s) := by
  induction front generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, blockObservation, execute, List.foldl_cons]
    rw [ih]
    rfl

private theorem firstTrace {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (sig : s.regs.get .r12 = t.regs.get .r12) :
    blockObservation compareFirst s = blockObservation compareFirst t := by
  simp only [compareFirst, blockObservation]
  rw [load_word_effect s .rax .rsp 0 4 sl, load_word_effect t .rax .rsp 0 4 tl]
  simp only [loadWord, fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne _ .rax .r12 _ (by decide),
    pc, sp, sig]

private theorem nextTrace {s t : Cpu} (off : Val) (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (sig : s.regs.get .r12 = t.regs.get .r12) :
    blockObservation (compareNext off) s = blockObservation (compareNext off) t := by
  have ls := (load_word_effect s .rcx .rsp off 5 sl)
  have lt := (load_word_effect t .rcx .rsp off 5 tl)
  have liveA : (step (loadWord .rcx .rsp off 5) s).ms = none := by rw [ls]; exact sl
  have liveB : (step (loadWord .rcx .rsp off 5) t).ms = none := by rw [lt]; exact tl
  simp only [compareNext, blockObservation]
  rw [step_xor_reg_op _ _ false _ (by exact liveA) rfl,
    step_xor_reg_op _ _ false _ (by exact liveB) rfl]
  rw [ls, lt]
  simp only [loadWord, fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne _ .rcx .r12 _ (by decide),
    pc, sp, sig]

theorem comparison_public {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (sig : s.regs.get .r12 = t.regs.get .r12) :
    blockObservation compareCode s = blockObservation compareCode t := by
  have extend {a b c d v w n} (h₁ : Accumulator a c v n) (h₂ : Accumulator b d w n)
      (pc : a.rip = b.rip) (sp : a.regs.get .rsp = b.regs.get .rsp)
      (sig : a.regs.get .r12 = b.regs.get .r12) :
      c.rip = d.rip ∧ c.regs.get .rsp = d.regs.get .rsp ∧ c.regs.get .r12 = d.regs.get .r12 :=
    ⟨by rw [h₁.pc, h₂.pc, pc], by rw [h₁.stack, h₂.stack, sp],
      by rw [h₁.signature, h₂.signature, sig]⟩
  have al := first s sl
  have ar := first t tl
  obtain ⟨ap, asp, ag⟩ := extend al ar pc sp sig
  have bl := next _ 8 al.live
  have br := next _ 8 ar.live
  obtain ⟨bp, bs, bg⟩ := extend bl br ap asp ag
  have cl := next _ 16 bl.live
  have cr := next _ 16 br.live
  obtain ⟨cp, cs, cg⟩ := extend cl cr bp bs bg
  simp only [compareCode, List.append_assoc, blockObservation_join]
  rw [firstTrace sl tl pc sp sig, nextTrace 8 al.live ar.live ap asp ag,
    nextTrace 16 bl.live br.live bp bs bg, nextTrace 24 cl.live cr.live cp cs cg]

private theorem observation_count (code : List Instr) (s : Cpu) :
    (blockObservation code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [blockObservation, List.length_cons, ih]

theorem EntryInput.finishPair {profile base scope root other s t seen}
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (l : Cursor base root scope seen s 440) (r : Cursor base other scope seen t 440)
    (matching : SamePublic a b)
    (lh : expected a = ⟨0, some (decide (fieldAt s (s.regs.get .rsp) = signatureR root))⟩)
    (rh : expected b = ⟨0, some (decide (fieldAt t (t.regs.get .rsp) = signatureR other))⟩) :
    ∃ events, Replay scope s events (returned (flagTail s)) ∧
      Replay scope t events (returned (flagTail t)) ∧ events.length = 24 ∧
      SerialResult root (returned (flagTail s)) (expected a) ∧
      SerialResult other (returned (flagTail t)) (expected b) := by
  obtain ⟨es, pathL, obsL, resL, pcL, spL, liveL⟩ := a.goodFlag l lh
  obtain ⟨et, pathR, obsR, resR, pcR, spR, liveR⟩ := b.goodFlag r rh
  have cmp := comparison_public l.live r.live (l.pc.trans r.pc.symm)
    (l.regs.stack.trans (matching.stack ▸ r.regs.stack.symm))
    (l.regs.signature.trans (matching.signature ▸ r.regs.signature.symm))
  have back := restoredTrace (pcL.trans pcR.symm) (spL.trans (matching.stack ▸ spR.symm)) liveL liveR
  have same : es = et := by rw [obsL, obsR, cmp, matching.output, back]
  refine ⟨_, pathL, same.symm ▸ pathR, ?_, resL, resR⟩
  rw [obsL]
  simp only [List.length_append, observation_count]
  rfl

end Crypto.Ed25519.Verify.X86_64
