import Proofs.X25519Invert.X86Value
import Proofs.X25519Invert.X86Copy

namespace Crypto.X25519.Invert.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect storeImmediate store_immediate_effect execute_append)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Mul.X86_64 (writes nthWord)

def setAccumulator : List Instr := [storeImmediate .rsp 32 1 9, storeImmediate .rsp 40 0 9,
  storeImmediate .rsp 48 0 9, storeImmediate .rsp 56 0 9, ⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩]

def initializePrefix := copyPrefix .rsi .rsp 0 0 (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 4 else 5) 4

def finishPrefix := copyPrefix .rsp .rbx 32 0 (fun _ => 5) (fun i => if i = 0 then 3 else 4) 4

theorem init_split : entryBody = [move .rbx .rdi] ++ initializePrefix ++ setAccumulator := by decide +kernel
theorem finish_split : finishBody = finishPrefix := by decide +kernel

def initWrites (s : Cpu) : Mem :=
  writes (writes s.mem (s.regs.get .rsp) (nthWord (memoryWords s (s.regs.get .rsi))) 4)
    (s.regs.get .rsp + 32#64) (nthWord ⟨1, 0, 0, 0⟩) 4

set_option maxRecDepth 8192 in
private theorem accumulator_writes (s : Cpu) (live : s.ms = none) :
    let out := execute setAccumulator s
    out.mem = writes s.mem (s.regs.get .rsp + 32#64) (nthWord ⟨1, 0, 0, 0⟩) 4 := by
  simp (config := {decide := true}) [setAccumulator, execute, store_immediate_effect, live, step_mov_reg_imm,
    nthWord, writes, BitVec.add_assoc]

theorem initialize_effect (s : Cpu) (live : s.ms = none)
    (apart : ∀ i < 4, ∀ j : Fin 8, 32 ≤
      ((s.regs.get .rsi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val) - s.regs.get .rsp).toNat) :
    let out := execute entryBody s
    out.mem = initWrites s ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbx = s.regs.get .rdi ∧
      out.regs.get .r12 = 254#64 ∧ out.rip = s.rip + 79#64 ∧ out.ms = none := by
  let ready := step (move .rbx .rdi) s
  let copied := execute initializePrefix ready
  have state := move_effect s .rbx .rdi live
  have status : ready.ms = none := (congrArg Cpu.ms state).trans live
  have readyStack : ready.regs.get .rsp = s.regs.get .rsp := by
    change (step (move .rbx .rdi) s).regs.get .rsp = _
    rw [state, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp)]
  have src : ready.regs.get .rsi = s.regs.get .rsi := by
    change (step (move .rbx .rdi) s).regs.get .rsi = _
    rw [state, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsi)]
  have beforeMem : ready.mem = s.mem := by rw [show ready = _ from state]
  have copy := copy_prefix ready .rsi .rsp 0 0 (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 4 else 5)
    4 status (by decide) (by decide) (by
      intro i hi j
      rw [src, readyStack]
      simpa only [Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart i hi j)
  have derived := accumulator_writes copied copy.live
  obtain ⟨pc, count, dest, sp, finish⟩ := initialize_control s live
  refine ⟨?_, sp, dest, count, pc, finish⟩
  rw [init_split, execute_append, execute_append]
  change (execute setAccumulator copied).mem = _
  have localStack : copied.regs.get .rsp = ready.regs.get .rsp := copy.regs .rsp (by decide)
  rw [derived, localStack, show copied.mem = _ from copy.memory, readyStack, src, beforeMem]
  simp [initWrites, writes, memoryWords, nthWord, BitVec.add_assoc]

theorem finish_effect (s : Cpu) (live : s.ms = none)
    (apart : ∀ i < 4, ∀ j : Fin 8, 32 ≤
      ((s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val) - s.regs.get .rbx).toNat) :
    let out := execute finishBody s
    out.mem = writes s.mem (s.regs.get .rbx) (nthWord (accumulator s)) 4 ∧
      out.rip = s.rip + 35#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  have copy := copy_prefix s .rsp .rbx 32 0 (fun _ => 5) (fun i => if i = 0 then 3 else 4) 4 live
    (by decide) (by decide) (by intro i hi j; simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart i hi j)
  refine ⟨?_, finish_control s live⟩
  rw [finish_split, show (execute finishPrefix s).mem = _ from copy.memory]
  simp [accumulator, writes, memoryWords, nthWord, BitVec.add_assoc]

end Crypto.X25519.Invert.X86_64
