import Proofs.SHA512.InitCode
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadEffects
import Proofs.X86_64.Memory64
import Proofs.X86_64.PlatformFrame
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512.X86_64
set_option maxRecDepth 8192

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 platformState)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect saveWord save_word_effect
  storeImmediate store_immediate_effect immediate immediate_effect)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_outside)

def beginInstr : Instr := ⟨.lea .q .rsi {ripRel := true, disp := 0x9a9#64}, 7⟩
def zeroCount : Instr := storeImmediate .rdi 64#64 0#64 8
def setStatus : Instr := immediate .rax 0#64
def rawWidth (i : Nat) := if i = 0 then 3 else 4

def copyWord (i : Nat) : List Instr :=
  let off := BitVec.ofNat 64 (8 * i)
  [loadWord .rax .rsi off (rawWidth i), saveWord .rdi off .rax (rawWidth i)]

def copies : Nat → List Instr
  | 0 => []
  | n + 1 => copies n ++ copyWord n

def bodyCode := copies 8 ++ [zeroCount, setStatus]
def tailCode := bodyCode ++ [returnInstr]

theorem code_parts : x86Ops = beginInstr :: tailCode := rfl

def buffer (s : Cpu) := s.regs.get .rdi
def linkPtr (s : Cpu) := s.regs.get .rsp
def pool (s : Cpu) := s.rip + 0x9b0#64
def readIV (s : Cpu) (i : Nat) := (byteView s.mem).read64 (pool s + BitVec.ofNat 64 (8 * i))
def outputWord (s : Cpu) (i : Nat) := if i < 8 then readIV s i else 0#64

structure Operands (s : Cpu) : Prop where
  live : s.ms = none
  returnCanonical : canonical (s.mem.readSize .q (linkPtr s)) = true
  separate : ∀ i < 8, ∀ j : Fin 8,
    72 ≤ (pool s + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val - buffer s).toNat
  linkSeparate : ∀ j : Fin 8, 72 ≤ (linkPtr s + BitVec.ofNat 64 j.val - buffer s).toNat

theorem begin_effect (s : Cpu) (live : s.ms = none) :
    step beginInstr s = {s with regs := s.regs.set .rsi (pool s), rip := s.rip + 7#64} := by
  rw [beginInstr, step_lea _ _ _ live rfl]
  simp [pool, Value.writeView_q, Ea.offset, BitVec.add_assoc]

private theorem run_append (xs ys : List Instr) (s : Cpu) :
    execute (xs ++ ys) s = execute ys (execute xs s) := by simp [execute, List.foldl_append]

private theorem copy_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    execute (copyWord i) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsi + BitVec.ofNat 64 (8 * i)))
      mem := s.mem.writeSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i))
        (s.mem.readSize .q (s.regs.get .rsi + BitVec.ofNat 64 (8 * i)))
      rip := s.rip + BitVec.ofNat 64 (rawWidth i) + BitVec.ofNat 64 (rawWidth i)} := by
  simp (config := {decide := true}) [copyWord, execute, load_word_effect, save_word_effect, live,
    Regs.get_set_ne, Regs.get_set_same]

abbrev savedOnEntry (r : GPR) : Prop := r ≠ .rax ∧ r ≠ .rsi

private structure Progress (s now : Cpu) (count : Nat) : Prop where
  memory : byteView now.mem = writeWords (byteView s.mem) (buffer s) (readIV s) count
  source : now.regs.get .rsi = pool s
  regs : ∀ r, savedOnEntry r → now.regs.get r = s.regs.get r
  platform : platformState now = platformState s
  live : now.ms = none

private theorem copy_all (s : Cpu) (ops : Operands s) (n : Nat) (bound : n ≤ 8) :
    Progress s (execute (copies n) (step beginInstr s)) n := by
  induction n with
  | zero =>
    change Progress s (step beginInstr s) 0
    rw [begin_effect s ops.live]
    refine ⟨rfl, ?_, ?_, rfl, ops.live⟩
    · change (s.regs.set .rsi (pool s)).get .rsi = pool s
      exact Regs.get_set_same _ _ _
    · intro r h
      change (s.regs.set .rsi (pool s)).get r = s.regs.get r
      exact Regs.get_set_ne _ _ _ _ (Ne.symm h.2)
  | succ n ih =>
    rw [copies, run_append]
    let prev := execute (copies n) (step beginInstr s)
    have facts : Progress s prev n := ih (by omega)
    rw [copy_effect prev n facts.live]
    have addr : prev.regs.get .rdi = buffer s := facts.regs _ (by decide)
    have source : prev.mem.readSize .q (prev.regs.get .rsi + BitVec.ofNat 64 (8 * n)) = readIV s n := by
      rw [facts.source, byteView_read64, facts.memory]
      exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _
        ((by omega : 8 * n ≤ 72).trans (ops.separate n (by omega) j)))
    refine ⟨?_, ?_, ?_, facts.platform, facts.live⟩
    · rw [byteView_write64, addr, source, facts.memory]
      rfl
    · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsi)]
      exact facts.source
    · intro r stable
      rw [Regs.get_set_ne _ _ _ _ (Ne.symm stable.1)]
      exact facts.regs r stable

def x86Run (s : Cpu) := execute x86Ops s

set_option maxRecDepth 8192 in
theorem x86_effect (s : Cpu) (ops : Operands s) :
    let out := x86Run s
    byteView out.mem = writeWords (byteView s.mem) (buffer s) (outputWord s) 9 ∧
      out.regs.get .rax = 0#64 ∧ out.rip = s.mem.readSize .q (linkPtr s) ∧
      out.regs.get .rsp = linkPtr s + 8#64 ∧ out.ms = none ∧
      (∀ r, savedOnEntry r → r ≠ .rsp → out.regs.get r = s.regs.get r) ∧
      platformState out = platformState s := by
  let body := execute (copies 8) (step beginInstr s)
  have copied := copy_all s ops 8 (by decide)
  change Progress s body 8 at copied
  have header (n : Nat) (bound : n ≤ 8) :
      writeWords (byteView s.mem) (buffer s) (readIV s) n =
        writeWords (byteView s.mem) (buffer s) (outputWord s) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [writeWords, ih (by omega), outputWord, if_pos (by omega : n < 8)]
  have stored := store_immediate_effect body .rdi 64#64 0#64 8 copied.live
  let done := step setStatus (step zeroCount body)
  have changed : done = {body with
      regs := body.regs.set .rax 0#64
      mem := body.mem.writeSize .q (buffer s + 64#64) 0#64
      rip := body.rip + 8#64 + 5#64} := by
    unfold done zeroCount setStatus
    rw [immediate_effect _ _ _ (by decide) (by rw [stored]; exact copied.live), stored]
    rw [show body.regs.get .rdi = buffer s from copied.regs _ (by decide)]
  have memory : byteView done.mem = writeWords (byteView s.mem) (buffer s) (outputWord s) 9 := by
    rw [changed, byteView_write64, copied.memory, header 8 (by decide)]
    try rfl
  have sp : done.regs.get .rsp = linkPtr s := by
    rw [changed, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact copied.regs _ (by decide)
  have link : done.mem.readSize .q (done.regs.get .rsp) = s.mem.readSize .q (linkPtr s) := by
    rw [sp, byteView_read64, byteView_read64, memory]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (ops.linkSeparate j))
  have running : done.stopped = false := by rw [changed]; simp [Cpu.stopped, copied.live]
  have last := return_effect done running (by rw [link]; exact ops.returnCanonical)
  have run : x86Run s = step returnInstr done := by
    unfold x86Run
    rw [code_parts]
    change execute tailCode (step beginInstr s) = _
    rw [tailCode, run_append, bodyCode, run_append]
    rfl
  rw [run, last]
  refine ⟨memory, ?_, link, ?_, ?_, ?_, ?_⟩
  · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rax), changed, Regs.get_set_same]
  · rw [Regs.get_set_same, sp]
  · rw [changed]; exact copied.live
  · intro r other away
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm away), changed, Regs.get_set_ne _ _ _ _ (Ne.symm other.1)]
    exact copied.regs r other
  · rw [changed]; exact copied.platform

#print axioms x86_effect
end Crypto.SHA512.X86_64
