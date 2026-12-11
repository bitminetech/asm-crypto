import Proofs.Ed25519Sub.X86Serial
import Proofs.X25519Cswap.X86Word
import Proofs.X25519Cswap.MemoryPrefix

namespace Crypto.X25519Cswap.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (savedReg platformState byteView byteView_read64 byteView_write64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells)
open Crypto.Reference (x25519Cswap)

def wordsBody : List Instr := [0, 8, 16, 24].flatMap swapWord

def body : List Instr := wordsBody ++ [zeroStatus]

def runPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => execute (swapWord (8 * n)) (runPrefix s n)

private theorem body_eq (s : Cpu) : execute wordsBody s = runPrefix s 4 := by
  simp [wordsBody, runPrefix, execute_append]

private theorem word_memory (s : Cpu) (n : Nat) (swap : Bool) :
    byteView (swapMemory s (8 * n) swap) =
      exchangeSlice (byteView s.mem) (wordOffset (s.regs.get .rdi) n) (wordOffset (s.regs.get .rsi) n) 1 swap := by
  cases swap <;> simp [swapMemory, exchangeSlice, wordOffset, wordAddress, memoryWord,
    writeWords, byteView_read64, byteView_write64]

structure PrefixResult (s : Cpu) (n : Nat) (swap : Bool) (out : Cpu) : Prop where
  memory : byteView out.mem = exchangePrefix (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) swap n
  left : out.regs.get .rdi = s.regs.get .rdi
  right : out.regs.get .rsi = s.regs.get .rsi
  mask : out.regs.get .rdx = s.regs.get .rdx
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s

theorem prefix_result (s : Cpu) (swap : Bool) (n : Nat) (live : s.ms = none) (mask : s.regs.get .rdx = maskWord swap) :
    PrefixResult s n swap (runPrefix s n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, live, fun _ => rfl, rfl⟩
  | succ n prior =>
    let before := runPrefix s n
    have step := swapWord_effect before (8 * n) swap prior.live (prior.mask.trans mask)
    refine ⟨?_, step.left.trans prior.left, step.right.trans prior.right, step.mask.trans prior.mask,
      step.stack.trans prior.stack, step.live, fun i => (step.saved i).trans (prior.saved i),
      step.platform.trans prior.platform⟩
    change byteView (execute (swapWord (8 * n)) before).mem = _
    rw [step.memory, word_memory, show byteView before.mem = _ from prior.memory,
      show before.regs.get .rdi = _ from prior.left, show before.regs.get .rsi = _ from prior.right]
    rfl

set_option maxRecDepth 8192 in
theorem body_stack (s : Cpu) (swap : Bool) (live : s.ms = none) (mask : s.regs.get .rdx = maskWord swap) :
    (execute body s).regs.get .rsp = s.regs.get .rsp := by
  rw [body, execute_append, body_eq]
  have unchanged : (execute [zeroStatus] (runPrefix s 4)).regs.get .rsp = (runPrefix s 4).regs.get .rsp := by
    change (step zeroStatus (runPrefix s 4)).regs.get .rsp = _
    rw [zeroStatus, step_xor_reg_reg _ _ _ (prefix_result s swap 4 live mask).live]
    simp [Cpu.setReg, Value.writeView, Regs.get_set_ne]
  rw [unchanged]
  exact (prefix_result s swap 4 live mask).stack

def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

structure Geometry (s : Cpu) : Prop where
  fields : FieldRegions (s.regs.get .rdi) (s.regs.get .rsi)
  linkValid : (returnRegion s).Valid
  linkLeft : (returnRegion s).Disjoint (fieldRegion (s.regs.get .rdi))
  linkRight : (returnRegion s).Disjoint (fieldRegion (s.regs.get .rsi))

def referenceOutput (s : Cpu) (swap : Bool) :=
  x25519Cswap swap
    (fun i => memoryWord (byteView s.mem) (s.regs.get .rdi) i.val)
    (fun i => memoryWord (byteView s.mem) (s.regs.get .rsi) i.val)

structure SerialResult (s : Cpu) (swap : Bool) (out : Cpu) : Prop where
  status : out.regs.get .rax = 0
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s
  left : ∀ i : Fin 4, memoryWord (byteView out.mem) (s.regs.get .rdi) i.val = (referenceOutput s swap).1 i
  right : ∀ i : Fin 4, memoryWord (byteView out.mem) (s.regs.get .rsi) i.val = (referenceOutput s swap).2 i
  frame : ∀ p, ¬(fieldRegion (s.regs.get .rdi)).Contains p → ¬(fieldRegion (s.regs.get .rsi)).Contains p →
    out.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
theorem serial_result (s : Cpu) (swap : Bool) (layout : Geometry s) (live : s.ms = none)
    (mask : s.regs.get .rdx = maskWord swap) (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    SerialResult s swap (execute code s) := by
  let before := runPrefix s 4
  let ready := step zeroStatus before
  have prior := prefix_result s swap 4 live mask
  have effect : PrefixResult s 4 swap ready := by
    have stepEq := step_xor_reg_reg (len := 2) .d .rax .rax prior.live
    have keep (r : GPR) (ne : r ≠ .rax) : ready.regs.get r = before.regs.get r := by
      rw [show ready = step zeroStatus before from rfl, zeroStatus, stepEq]
      exact Regs.get_set_ne _ _ _ _ (Ne.symm ne)
    refine ⟨?_, (keep _ (by decide)).trans prior.left, (keep _ (by decide)).trans prior.right,
      (keep _ (by decide)).trans prior.mask, (keep _ (by decide)).trans prior.stack, ?_,
      fun i => (keep _ (by fin_cases i <;> decide +kernel)).trans (prior.saved i), ?_⟩
    · exact (congrArg byteView (Crypto.Ed25519.Sub.X86_64.status_effect before prior.live).2.1).trans prior.memory
    · exact (Crypto.Ed25519.Sub.X86_64.status_effect before prior.live).2.2
    · rw [show ready = step zeroStatus before from rfl, zeroStatus, stepEq]
      exact prior.platform
  have returnMem : ready.mem.readSize .q (ready.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [show ready.regs.get .rsp = _ from effect.stack, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro i
    rw [show byteView ready.mem = _ from effect.memory]
    have link := caller_region_contains_offset _ layout.linkValid i.val i.isLt
    exact exchangePrefix_frame _ layout.fields swap 4 (by decide) _
      (fun h => layout.linkLeft _ ⟨link, h⟩) (fun h => layout.linkRight _ ⟨link, h⟩)
  have bodyShape : code = body ++ [⟨.ret, 1⟩] := rfl
  have returned : execute code s =
      { ready with
        regs := ready.regs.set .rsp (ready.regs.get .rsp + 8#64)
        rip := s.mem.readSize .q (s.regs.get .rsp)} := by
    rw [bodyShape, execute_append, body, execute_append, body_eq]
    change step ⟨.ret, 1⟩ ready = _
    have canReturn : canonical (ready.readMem .q (ready.regs.get .rsp)) = true := by
      change canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true
      rwa [returnMem]
    rw [step_ret_taken effect.live canReturn]
    change { ready.setReg .q .rsp (ready.regs.get .rsp + 8#64) with
      rip := ready.mem.readSize .q (ready.regs.get .rsp) } = _
    simp only [returnMem, Cpu.setReg, Value.writeView_q, Bool.false_eq_true, if_false]
  rw [returned]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (ready.regs.set .rsp (ready.regs.get .rsp + 8#64)).get .rax = 0
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rax)]
    change ready.regs.get .rax = 0
    exact (Crypto.Ed25519.Sub.X86_64.status_effect before prior.live).1
  · rfl
  · change (ready.regs.set .rsp (ready.regs.get .rsp + 8#64)).get .rsp = _
    rw [Regs.get_set_same, show ready.regs.get .rsp = _ from effect.stack]
  · exact effect.live
  · intro i
    have other : savedReg i ≠ .rsp := by fin_cases i <;> decide +kernel
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm other)]
    exact effect.saved i
  · exact effect.platform
  · intro i
    change memoryWord (byteView ready.mem) _ _ = _
    rw [effect.memory, (exchangePrefix_words _ layout.fields swap 4 (by decide) i).1]
    have inside := i.isLt
    cases swap <;> simp [referenceOutput, x25519Cswap, inside]
  · intro i
    change memoryWord (byteView ready.mem) _ _ = _
    rw [effect.memory, (exchangePrefix_words _ layout.fields swap 4 (by decide) i).2]
    have inside := i.isLt
    cases swap <;> simp [referenceOutput, x25519Cswap, inside]
  · intro p outsideA outsideB
    change (byteView ready.mem).read8 p = (byteView s.mem).read8 p
    have cells : (byteView ready.mem).cells p = (byteView s.mem).cells p := by
      rw [effect.memory]
      exact exchangePrefix_frame _ layout.fields swap 4 (by decide) _ outsideA outsideB
    exact Crypto.ARM64.Imported.read8_of_cell p cells

end Crypto.X25519Cswap.X86_64
