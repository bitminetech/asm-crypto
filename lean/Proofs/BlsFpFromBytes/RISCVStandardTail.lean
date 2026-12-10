import Proofs.BlsFpFromBytes.RISCVStandardPrepared
import Proofs.BlsFpCanonical.RISCVReturn

namespace Crypto.BlsFpFromBytes.StandardRISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.BlsFpCanonical.RISCV64 (epilogue afterFrame frame_exit restored_stack after_frame_memory
  savedReg saved_register_restored frameBase frameMemory reserve saved)
open Crypto.BlsFpCanonical.RISCV64 (frame_words)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

def report (s : CPU) (code : Addr) : CPU := {(s.put 10#5 code) with pc := s.pc + 2#64}

theorem report_effect (s : CPU) (code : Addr) : (scalar (.addi 10 0 code) 2).step s = report s code := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, report, CPU.advance, CPU.put, zero]

structure Returned (s out : CPU) (code : Addr) : Prop where
  status : out.reg 10#5 = code
  pc : out.pc = s.mem.read64 (s.reg 2#5 + 48#64) &&& (-2#64)
  stack : out.reg 2#5 = s.reg 2#5 + 160#64
  memory : out.mem = s.mem
  saved : ∀ i : Fin 13, out.reg (savedReg i) = s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * i.val))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tail_effect (s : CPU) (code : Addr) : Returned s (execute (tail code) s) code := by
  let t := report s code
  have sp : t.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [t, report, CPU.reg, CPU.put]
  have form : tail code = [scalar (.addi 10 0 code) 2] ++ epilogue := rfl
  rw [form, execute_append, show execute [scalar (.addi 10 0 code) 2] s = t from report_effect s code, frame_exit]
  constructor
  · rw [← frame_exit]
    have keep (ops : List Op) (u : CPU) (allowed : ops.all (fun i => !(i.target == some 10#5)) = true) :
        (execute ops u).reg 10#5 = u.reg 10#5 := by
      induction ops generalizing u with
      | nil => rfl
      | cons i later ih =>
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at allowed
        exact (ih (i.step u) allowed.2).trans (i.keeps_register u 10#5 allowed.1)
    rw [keep epilogue t (by decide +kernel)]
    simp (config := {decide := true}) [t, report, CPU.reg, CPU.put]
  · change t.mem.read64 (t.reg 2#5 + 48#64) &&& (-2#64) = _
    rw [sp]; rfl
  · rw [restored_stack, sp]
  · exact after_frame_memory t
  · intro i
    rw [saved_register_restored, sp]; rfl

theorem original_save (s : CPU) (i : Fin 13) :
    (frameMemory s).read64 (frameBase s + BitVec.ofNat 64 (48 + 8 * i.val)) = s.reg (savedReg i) := by
  have keep : (reserve s).reg (savedReg i) = s.reg (savedReg i) := by
    obtain ⟨i, h⟩ := i
    interval_cases i <;> simp (config := {decide := true}) [reserve, savedReg, saved, CPU.reg, CPU.put]
  rw [frame_words, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact (writeWords_word _ _ _ _ _ i.isLt (by decide)).trans keep

def rejection (s : CPU) : CPU := execute (tail 10) (decided s)

structure Rejection {base : Addr} (c : Invocation base) : Prop where
  status : (rejection c.cpu).reg 10#5 = 10#64
  pc : (rejection c.cpu).pc = c.cpu.reg 1#5
  stack : (rejection c.cpu).reg 2#5 = c.cpu.reg 2#5
  memory : (rejection c.cpu).mem = frameMemory c.cpu
  saved : ∀ i : Fin 13, (rejection c.cpu).reg (savedReg i) = c.cpu.reg (savedReg i)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem reject_effect {base : Addr} (c : Invocation base) : Rejection c := by
  have returned : Returned (decided c.cpu) (rejection c.cpu) 10 := tail_effect _ _
  have stack := decision_stack c.cpu
  have memory := decision_memory c.cpu
  refine ⟨returned.status, ?_, ?_, returned.memory.trans memory, ?_⟩
  · rw [returned.pc, stack, memory]
    have ret : (frameMemory c.cpu).read64 (frameBase c.cpu + 48#64) = c.cpu.reg 1#5 := original_save c.cpu 0
    rw [ret]
    apply Crypto.Poly1305.RISCV64.align_link
    exact c.returnAlign
  · rw [returned.stack, stack, frameBase]
    exact BitVec.sub_add_cancel _ _
  · intro i
    rw [returned.saved, stack, memory]
    exact original_save c.cpu i

theorem reject_no_output_write {base : Addr} (c : Invocation base) (p : Addr)
    (inside : (outputRegion c.cpu).Contains p) :
    (rejection c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [(reject_effect c).memory]
  exact frame_keeps c p (fun member => c.stackOutput p ⟨member, inside⟩)

end Crypto.BlsFpFromBytes.StandardRISCV64
