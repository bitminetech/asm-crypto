import Proofs.BlsPsi.X86ADXInvocation

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 platformState savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.BlsFpNeg (modulus modulusWords negateWords negateWords_reference)
open Crypto.BlsFpNeg.X86_64 (memoryWords stackAddr writeWords)
open Crypto.BlsFpNeg.X86_64.Standard (entryMoves body clobbers prefix_effect fullCode
  body_frame prefix_preserves zeroStatus clear_step entry_serial entry_body_serial entry_body_ethlib)

namespace Neg
export Crypto.BlsFpNeg.X86_64.Standard.ActualRules (Replay EntryGrants EntryPublic)
abbrev program := fullCode
abbrev path := @Crypto.BlsFpNeg.X86_64.Standard.ActualRules.entry_path
abbrev public_trace := @Crypto.BlsFpNeg.X86_64.Standard.ActualRules.entry_public
def inputAddr (s : Cpu) := s.regs.get .rdi
def resultAddr (s : Cpu) := s.regs.get .rsi
def input (s : Cpu) := memoryWords s (inputAddr s)
def answer (s : Cpu) := negateWords (input s)
end Neg

open Neg (inputAddr resultAddr input answer)

structure NegCall (base : Val) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  code : loaded BlsFpNeg.StandardImage.x86Instructions base s
  grants : Neg.EntryGrants base a s
  wx : ∀ p, a.executable p → ¬a.writable p
  constants : memoryWords s (base+BitVec.ofNat 64 BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords
  valid : (memoryWords s (inputAddr s)).value < modulus
  returnCanonical : canonical (s.mem.readSize .q (stackAddr s)) = true
  linkOutside : ∀ i : Fin 8, 48 ≤ (stackAddr s+BitVec.ofNat 64 i.val-resultAddr s).toNat

def negated (s : Cpu) := execute Neg.program s

structure NegEffect (s t : Cpu) : Prop where
  mem : byteView t.mem = writeWords (byteView s.mem) (resultAddr s) (answer s)
  pc : t.rip = s.mem.readSize .q (stackAddr s)
  stack : t.regs.get .rsp = stackAddr s+8#64
  live : t.ms = none
  regs : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : BlsFpNeg.Result (input s).bytes (answer s).bytes

set_option maxRecDepth 16000 in
theorem neg_effect {base : Val} {a : Authority} {s : Cpu} (c : NegCall base a s) : NegEffect s (negated s) := by
  have constant : memoryWords s (s.rip+BitVec.ofNat 64 BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords := by
    rw [c.pc]; exact c.constants
  have apart := c.linkOutside
  obtain ⟨memory, live, ret, stack, _, _⟩ :=
    entry_serial s c.live constant c.valid c.returnCanonical apart
  let mid := execute entryMoves s
  let written := execute body mid
  let cleared := step zeroStatus written
  obtain ⟨_, _, prefixSp, _, prefixLive, _⟩ := prefix_effect s c.live
  have bodySp : written.regs.get .rsp = s.regs.get .rsp :=
    (body_frame body mid prefixLive (fun _ h => h) .rsp (by simp [clobbers])).trans prefixSp
  obtain ⟨_, running, _⟩ := entry_body_serial s c.live constant c.valid
  obtain ⟨clearLive, _, clearMem, clearRegs⟩ := clear_step written (by simpa [written, mid] using running)
  have clearSp : cleared.regs.get .rsp = s.regs.get .rsp := by
    change (step zeroStatus written).regs.get .rsp = _
    rw [clearRegs, Regs.get_set_ne]
    exact bodySp
    decide
  have bodyMemory : byteView written.mem = writeWords (byteView s.mem) (s.regs.get .rsi)
      (negateWords (memoryWords s (s.regs.get .rdi))) := (entry_body_ethlib s c.live constant c.valid).1
  have clearLink : cleared.mem.readSize .q (cleared.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [clearSp, show cleared.mem = written.mem from clearMem, byteView_read64, byteView_read64, bodyMemory, writeWords]
    exact read64_eq_of_cells _ (fun i => writeWords_outside _ _ _ _ _ (apart i))
  have ready : cleared.stopped = false := by simp [Cpu.stopped, show cleared.ms = none from clearLive]
  have retEffect := return_effect cleared ready (by rw [clearLink]; exact c.returnCanonical)
  have execution : execute fullCode s = step returnInstr cleared := by
    simp only [fullCode, execute, List.foldl_append, List.foldl_cons, List.foldl_nil, cleared, written, mid]
  have preserved (i : Fin 6) : (execute fullCode s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
    have hrax : savedReg i ≠ .rax := by revert i; decide +kernel
    have hrdi : savedReg i ≠ .rdi := by revert i; decide +kernel
    have hrsi : savedReg i ≠ .rsi := by revert i; decide +kernel
    have hrsp : savedReg i ≠ .rsp := by revert i; decide +kernel
    have hclobbers : savedReg i ∉ clobbers := by revert i; decide +kernel
    rw [execution, retEffect, Regs.get_set_ne _ _ _ _ (Ne.symm hrsp)]
    change cleared.regs.get (savedReg i) = _
    rw [show cleared.regs = written.regs.set .rax 0 from clearRegs, Regs.get_set_ne _ _ _ _ (Ne.symm hrax)]
    exact (body_frame body mid prefixLive (fun _ h => h) _ hclobbers).trans
      (prefix_preserves s c.live _ hrax hrdi hrsi)
  exact ⟨memory, ret, stack, live, preserved, negateWords_reference _ c.valid⟩

theorem negate_pair {base : Val} {a b : Authority} {s t : Cpu}
    (left : NegCall base a s) (right : NegCall base b t) (same : Neg.EntryPublic s t) :
    ∃ events, Neg.Replay BlsFpNeg.StandardImage.x86Instructions base a s Neg.program events (negated s) ∧
      Neg.Replay BlsFpNeg.StandardImage.x86Instructions base b t Neg.program events (negated t) ∧
      NegEffect s (negated s) ∧ NegEffect t (negated t) := by
  obtain ⟨trace,l⟩ := Neg.path left.pc left.code left.live left.grants left.wx
  obtain ⟨other,r⟩ := Neg.path right.pc right.code right.live right.grants right.wx
  rw [← Neg.public_trace l r left.live right.live same left.pc] at r
  exact ⟨trace,l,r,neg_effect left,neg_effect right⟩

end Crypto.BlsPsi.X86_64.ADX
