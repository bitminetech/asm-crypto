import Proofs.X25519Invert.X86Value
import Proofs.X25519Invert.X86Copy

namespace Crypto.X25519.Invert.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect storeImmediate store_immediate_effect execute_append)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Mul.Standard.X86_64 (writes nthWord)

def setAccumulator : List Instr := [storeImmediate .rsp 32 1 9, storeImmediate .rsp 40 0 9,
  storeImmediate .rsp 48 0 9, storeImmediate .rsp 56 0 9, ⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩]

def finishPrefix := copyPrefixWith .rcx .rsp .rbx 32 0 (fun _ => 5) (fun i => if i = 0 then 3 else 4) 4

theorem init_split : entryBody = [move .rbx .rsi, move .r13 .rdi] ++ setAccumulator := by decide +kernel
theorem finish_split : finishBody = finishPrefix := by decide +kernel

def initWrites (s : Cpu) : Mem :=
  writes s.mem (s.regs.get .rsp + 32#64) (nthWord ⟨1, 0, 0, 0⟩) 4

set_option maxRecDepth 8192 in
private theorem accumulator_writes (s : Cpu) (live : s.ms = none) :
    let out := execute setAccumulator s
    out.mem = writes s.mem (s.regs.get .rsp + 32#64) (nthWord ⟨1, 0, 0, 0⟩) 4 := by
  simp (config := {decide := true}) [setAccumulator, execute, store_immediate_effect, live, step_mov_reg_imm,
    nthWord, writes, BitVec.add_assoc]

theorem init_moves (s : Cpu) (live : s.ms = none) :
    let ready := execute [move .rbx .rsi, move .r13 .rdi] s
    ready.mem = s.mem ∧ ready.regs.get .rsp = s.regs.get .rsp ∧ ready.ms = none := by
  simp [execute, move_effect, live, Regs.get_set_ne]

theorem initialize_effect (s : Cpu) (live : s.ms = none) :
    let out := execute entryBody s
    out.mem = initWrites s ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbx = s.regs.get .rsi ∧
      out.regs.get .r13 = s.regs.get .rdi ∧ out.regs.get .r12 = 254#64 ∧ out.rip = s.rip + 48#64 ∧ out.ms = none := by
  let ready := execute [move .rbx .rsi, move .r13 .rdi] s
  obtain ⟨mem, readySP, readyLive⟩ := init_moves s live
  obtain ⟨pc, count, dest, src, sp, finish⟩ := initialize_control s live
  refine ⟨?_, sp, dest, src, count, pc, finish⟩
  rw [init_split, execute_append]
  exact (accumulator_writes ready readyLive).trans (by
    change writes ready.mem (ready.regs.get .rsp + 32#64) _ 4 = _
    rw [show ready.mem = s.mem from mem, show ready.regs.get .rsp = s.regs.get .rsp from readySP]
    rfl)

theorem finish_effect (s : Cpu) (live : s.ms = none)
    (apart : ∀ i < 4, ∀ j : Fin 8, 32 ≤
      ((s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val) - s.regs.get .rbx).toNat) :
    let out := execute finishBody s
    out.mem = writes s.mem (s.regs.get .rbx) (nthWord (accumulator s)) 4 ∧
      out.rip = s.rip + 35#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none ∧
      out.regs.get .rax = s.regs.get .rax := by
  have copy := copy_prefix_with s .rcx .rsp .rbx 32 0 (fun _ => 5) (fun i => if i = 0 then 3 else 4) 4 live
    (by decide) (by decide) (by intro i hi j; simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart i hi j)
  obtain ⟨pc, sp, status⟩ := finish_control s live
  refine ⟨?_, pc, sp, status, ?_⟩
  · rw [finish_split, show (execute finishPrefix s).mem = _ from copy.memory]
    simp [accumulator, writes, memoryWords, nthWord, BitVec.add_assoc]
  · rw [finish_split]
    exact copy.regs .rax (by decide)

end Crypto.X25519.Invert.X86_64
