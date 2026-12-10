import Proofs.BlsG1Uncompress.RISCVStoreOne

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords)

def zeroSetup : List Op := [insn (.addi 30 18 96) 4, insn (.addi 7 0 6) 2]
def zeroCycle : List Op := [insn (.store .double 0 30 0) 4, insn (.addi 30 30 8) 2,
  insn (.addi 7 7 (-1#64)) 2, insn (.branch .ne 7 0 (-8#64)) 4]
def zeroLoop (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute zeroCycle (zeroLoop s n)

theorem zero_code : zeroSetup ++ zeroCycle <:+: code := by decide +kernel

structure ZeroReady (s t : CPU) : Prop where
  dest : t.reg 30#5 = s.reg 18#5 + 96#64
  count : t.reg 7#5 = 6#64
  memory : t.mem = s.mem

set_option maxRecDepth 15000 in
theorem zero_setup_effect (s : CPU) : ZeroReady s (execute zeroSetup s) := by
  constructor <;> simp (config := {decide := true}) [zeroSetup, execute, insn, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, reg_advance, pc_put, pc_advance]

private theorem step_store (s : CPU) :
    (insn (.store .double 0 30 0#64) 4).step s =
      (s.advance 4).write (s.mem.write64 (s.reg 30#5) 0#64) := by
  change (s.advance 4).write (s.mem.write64 (s.reg 30#5 + 0#64) (s.reg 0#5)) = _
  rw [BitVec.add_zero, show s.reg 0#5 = 0#64 from reg_zero s]

private theorem step_addi (s : CPU) (r : Crypto.RISCV64.Reg) (d : BitVec 64) :
    (insn (.addi r r d) 2).step s = (s.advance 2).put r (s.reg r + d) := rfl

private theorem step_branch (s : CPU) :
    (insn (.branch .ne 7 0 (-8#64)) 4).step s =
      if s.reg 7#5 = 0#64 then s.advance 4 else {s with pc := s.pc - 8#64} := by
  simp [insn, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from reg_zero s, BitVec.sub_eq_add_neg]

private theorem zero_state (s : CPU) :
    execute zeroCycle s =
      {((s.put 30#5 (s.reg 30#5 + 8#64)).put 7#5 (s.reg 7#5 - 1#64)) with
        pc := if s.reg 7#5 = 1#64 then s.pc + 12#64 else s.pc,
        mem := s.mem.write64 (s.reg 30#5) 0#64} := by
  change (insn (.branch .ne 7 0 (-8#64)) 4).step
    ((insn (.addi 7 7 (-1#64)) 2).step
      ((insn (.addi 30 30 8#64) 2).step ((insn (.store .double 0 30 0#64) 4).step s))) = _
  rw [step_store, step_addi, step_addi, step_branch]
  simp (config := {decide := true}) only [reg_put, reg_advance, Crypto.RISCV64.reg_write, if_true, if_false,
    Crypto.RISCV64.pc_write, pc_put, pc_advance, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
  by_cases stop : s.reg 7#5 = 1#64
  · have h : s.reg 7#5 - 1#64 = 0#64 := by rw [stop]; rfl
    have hSource : s.reg 7 - 1#64 = 0#64 := h
    rw [if_pos hSource, if_pos stop]
    simp [CPU.advance, CPU.write, CPU.put, BitVec.add_assoc]
  · have h : s.reg 7#5 - 1#64 ≠ 0#64 := by intro z; apply stop; bv_omega
    have hSource : s.reg 7 - 1#64 ≠ 0#64 := h
    rw [if_neg hSource, if_neg stop]
    simp [CPU.advance, CPU.write, CPU.put, BitVec.add_assoc, BitVec.sub_eq_add_neg]

set_option maxRecDepth 15000 in
theorem zero_cycle_effect (s : CPU) :
    let out := execute zeroCycle s
    out.mem = s.mem.write64 (s.reg 30#5) 0#64 ∧ out.reg 30#5 = s.reg 30#5 + 8#64 ∧
      out.reg 7#5 = s.reg 7#5 - 1#64 ∧ out.pc = (if s.reg 7#5 = 1#64 then s.pc + 12#64 else s.pc) := by
  rw [zero_state]
  let moved := (s.put 30#5 (s.reg 30#5 + 8#64)).put 7#5 (s.reg 7#5 - 1#64)
  refine ⟨rfl, ?_, ?_, rfl⟩
  · change moved.reg 30#5 = _
    simp (config := {decide := true}) only [moved, reg_put, if_true, if_false]
  · change moved.reg 7#5 = _
    simp (config := {decide := true}) only [moved, reg_put, if_true, if_false]

private theorem last_word (n : Nat) (fit : n < 6) :
    (6#64 - BitVec.ofNat 64 n = 1#64) ↔ n + 1 = 6 := by
  constructor
  · intro h
    have word : 6#64 = BitVec.ofNat 64 (n + 1) := by
      rw [BitVec.ofNat_add]
      have restore := BitVec.sub_add_cancel (6#64) (BitVec.ofNat 64 n)
      rw [h, BitVec.add_comm] at restore
      exact restore.symm
    have values := congrArg BitVec.toNat word
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at values
    omega
  · intro h
    have : n = 5 := by omega
    subst n
    decide

set_option maxRecDepth 15000 in
theorem zero_prefix (s : CPU) (count : s.reg 7#5 = 6#64) (n : Nat) (fits : n ≤ 6) :
    let out := zeroLoop s n
    out.mem = writeWords s.mem (s.reg 30#5) (fun _ => 0#64) n ∧
      out.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8 * n) ∧
      out.reg 7#5 = 6#64 - BitVec.ofNat 64 n ∧
      out.pc = (if n = 6 then s.pc + 12#64 else s.pc) := by
  induction n with
  | zero => exact ⟨rfl, by simp [zeroLoop], by simpa using count, rfl⟩
  | succ n ih =>
    let mid := zeroLoop s n
    obtain ⟨mem, dest, ctr, pc⟩ := ih (by omega)
    obtain ⟨writes, inc, decr, branch⟩ := zero_cycle_effect mid
    change (execute zeroCycle mid).mem = _ ∧ (execute zeroCycle mid).reg 30#5 = _ ∧
      (execute zeroCycle mid).reg 7#5 = _ ∧ (execute zeroCycle mid).pc = _
    refine ⟨by rw [writes, mem, dest]; rfl, ?_, ?_, ?_⟩
    · rw [inc, dest, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [decr, ctr, BitVec.sub_sub, BitVec.ofNat_add]
    · rw [branch, pc, if_neg (by omega : n ≠ 6), ctr]
      by_cases last : n + 1 = 6
      · rw [if_pos last, if_pos ((last_word n (by omega)).mpr last)]
      · rw [if_neg last, if_neg (mt (last_word n (by omega)).mp last)]

theorem zero_output (s : CPU) :
    (zeroLoop (execute zeroSetup s) 6).mem =
      writeWords s.mem (s.reg 18#5 + 96#64) (fun _ => 0#64) 6 := by
  have setup := zero_setup_effect s
  have out := zero_prefix (execute zeroSetup s) setup.count 6 (by decide)
  rw [out.1, setup.memory, setup.dest]

theorem zero_output_bytes (s : CPU) :
    (Crypto.BlsFpNeg.ARM64.readWords (zeroLoop (execute zeroSetup s) 6).mem
      (s.reg 18#5 + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 0 := by
  rw [zero_output]
  let position := s.reg 18#5 + 96#64
  let cleared := writeWords s.mem position (fun _ => 0#64) 6
  have zero (i : Nat) (fits : i < 6) :
      cleared.read64 (position + BitVec.ofNat 64 (8 * i)) = 0 :=
    Crypto.HMACSHA256.ARM64.writeWords_word s.mem position (fun _ => 0#64) 6 i fits (by decide)
  have h0 : cleared.read64 position = 0 := by simpa using zero 0 (by decide)
  have h1 : cleared.read64 (position + 8#64) = 0 := zero 1 (by decide)
  have h2 : cleared.read64 (position + 16#64) = 0 := zero 2 (by decide)
  have h3 : cleared.read64 (position + 24#64) = 0 := zero 3 (by decide)
  have h4 : cleared.read64 (position + 32#64) = 0 := zero 4 (by decide)
  have h5 : cleared.read64 (position + 40#64) = 0 := zero 5 (by decide)
  change (Crypto.BlsFpNeg.ARM64.readWords cleared position).bytes = _
  change (Crypto.BlsFpNeg.Words.mk (cleared.read64 position)
    (cleared.read64 (position + 8#64)) (cleared.read64 (position + 16#64))
    (cleared.read64 (position + 24#64)) (cleared.read64 (position + 32#64))
    (cleared.read64 (position + 40#64))).bytes = _
  rw [h0, h1, h2, h3, h4, h5]
  decide +kernel

theorem zero_output_outside (s : CPU) (p : Crypto.RISCV64.Addr)
    (valid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 18#5 + 96#64) 6).Valid)
    (outside : ¬(Crypto.BlsFp12Conjugate.copiedRegion (s.reg 18#5 + 96#64) 6).Contains p) :
    (zeroLoop (execute zeroSetup s) 6).mem.cells p = s.mem.cells p := by
  rw [zero_output]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _
    (Crypto.ARM64.Imported.caller_outside_delta _ valid p outside)

end Crypto.BlsG1Uncompress.RISCV64
