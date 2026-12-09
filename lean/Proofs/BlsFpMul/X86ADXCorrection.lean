import Proofs.BlsFpMul.X86ADXProduct
import Proofs.KzgFrMul.X86SignedLow

namespace Crypto.BlsFpMul.X86_64.ADX

open X86
open Crypto.Poly1305 (Word)
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.Kzg.FrMul.X86_64 (imul_low)

def constantWord (s : Cpu) (base : Word) (off : Nat) : Word :=
  s.mem.readSize .q (base + BitVec.ofNat 64 (Standard.x86ADXModulusOffset + off))

def factorPrefix (start width : Nat) : List Instr := (correctionBody start width).take 3

private theorem linked_address (base : Word) (next off : Nat)
    (fits : next ≤ Standard.x86ADXModulusOffset + off) :
    base + BitVec.ofNat 64 next + BitVec.ofNat 64 (Standard.x86ADXModulusOffset + off - next) =
      base + BitVec.ofNat 64 (Standard.x86ADXModulusOffset + off) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (fun n => base + BitVec.ofNat 64 n) (by omega)

private theorem clears (s : Cpu) (live : s.ms = none) :
    X86.step StandardCall.clearStatus s = { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } := by
  rw [StandardCall.clearStatus, step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem factor_effect (s : Cpu) (start width : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (start + 133 + width))
    (fits : start + 144 + width ≤ Standard.x86ADXModulusOffset + 48) :
    let out := execute (factorPrefix start width) s
    out.regs.get .rdx = s.regs.get .r8 * constantWord s base 48 ∧
    out.regs.get .rax = 0#64 ∧ out.flags.cf = false ∧ out.flags.of = false ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = base + BitVec.ofNat 64 (start + 146 + width) ∧
    ∀ r, r ≠ .rdx → r ≠ .rax → out.regs.get r = s.regs.get r := by
  have address := linked_address base (start + 144 + width) 48 fits
  have shape : factorPrefix start width = [move .rdx .r8,
      ⟨.imulr .q .rdx (.mem (relative (BitVec.ofNat 64 (Standard.x86ADXModulusOffset + 48 - (start + 144 + width))))) none, 8⟩,
      StandardCall.clearStatus] := by simp [factorPrefix, correctionBody, Crypto.BlsFpMul.X86_64.mov, move]
  simp only [shape, execute, List.foldl_cons, List.foldl_nil, move_effect, live]
  rw [step_imulr _ _ _ _ (by simpa [Live] using live) (by decide) (by rfl)]
  simp (config := {decide := true}) [clears, live, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.getReg,
    Cpu.readOperand, Cpu.readMem, relative, Ea.addr, Ea.offset, Value.trunc_q, Value.writeView_q,
    imul_low, Regs.get_set_ne, Regs.get_set_same, pc, BitVec.add_assoc, ← BitVec.ofNat_add,
    address, constantWord, Flags.logic, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have delta : start + (width + (144 + (Standard.x86ADXModulusOffset + 48 - (start + (width + 144))))) =
      Standard.x86ADXModulusOffset + 48 := by omega
  simp only [delta, true_and]
  intro r a b
  simp [Regs.get_set_ne, Ne.symm a, Ne.symm b]

def poolColumns (start width : Nat) : List Instr := ((correctionBody start width).drop 3).take 18

def poolOperands (s : Cpu) (base : Word) : List Word :=
  [constantWord s base 0, constantWord s base 8, constantWord s base 16,
   constantWord s base 24, constantWord s base 32, constantWord s base 40]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem pool_columns_effect (s : Cpu) (start width : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (start + 146 + width))
    (fits : start + 260 + width ≤ Standard.x86ADXModulusOffset + 40) :
    let out := execute (poolColumns start width) s
    let expected := sweep (s.regs.get .rdx) (poolOperands s base) (values s) s.flags.cf s.flags.of
    values out = expected.1 ∧ out.flags.cf = expected.2.1 ∧ out.flags.of = expected.2.2 ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rdx = s.regs.get .rdx ∧
    out.regs.get .rsi = s.regs.get .rsi ∧ out.regs.get .rbx = s.regs.get .rbx ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r15 = s.regs.get .r15 := by
  have delta (n off : Nat) (fit : start + n + width ≤ Standard.x86ADXModulusOffset + off) :
      start + width + n + (Standard.x86ADXModulusOffset + off - (start + n + width)) =
        Standard.x86ADXModulusOffset + off := by omega
  have d0 := delta 155 0 (by omega)
  have d1 := delta 176 8 (by omega)
  have d2 := delta 197 16 (by omega)
  have d3 := delta 218 24 (by omega)
  have d4 := delta 239 32 (by omega)
  have d5 := delta 260 40 (by omega)
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero] at d0 d1 d2 d3 d4 d5
  simp (config := {decide := true}) [poolColumns, correctionBody, column, mulPool, execute,
    mulx_memory, adcx_register, adox_register, live, relative, Ea.lock, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Value.trunc_q, Value.writeView_q,
    Regs.get_set_same, Regs.get_set_ne, unsigned_product, Crypto.Poly1305.X86_64.adc_word, carry_value,
    values, poolOperands, constantWord, sweep, pc, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, d0, d1, d2, d3, d4, d5]


open Crypto.Kzg.FrMul (pack wordRadix)

def poolMulBody (start width : Nat) : List Instr := poolColumns start width ++ finishCarries

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem pool_body_value (s : Cpu) (start width : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (start + 146 + width))
    (fits : start + 260 + width ≤ Standard.x86ADXModulusOffset + 40)
    (top : (s.regs.get .r15).toNat < wordRadix - 2)
    (cf : s.flags.cf = false) (oflag : s.flags.of = false) :
    pack (allValues (execute (poolMulBody start width) s)) = pack (allValues s) +
      (s.regs.get .rdx).toNat * pack (poolOperands s base) := by
  let mid := execute (poolColumns start width) s
  let out := execute finishCarries mid
  have col := pool_columns_effect s start width base live pc fits
  have sw := sweep_value (s.regs.get .rdx) (poolOperands s base) (values s) s.flags.cf s.flags.of (by simp [values, poolOperands])
  have bridge : pack (values mid) + wordRadix ^ 6 * mid.flags.cf.toNat +
      wordRadix ^ 7 * mid.flags.of.toNat = pack (values s) + (s.regs.get .rdx).toNat * pack (poolOperands s base) := by
    dsimp only at sw
    rw [← col.1, ← col.2.1, ← col.2.2.1] at sw
    simpa [poolOperands, cf, oflag] using sw
  have frame := flush_effect mid col.2.2.2.2.1
  have bound : (mid.regs.get .r15).toNat < wordRadix - 2 := by rw [col.2.2.2.2.2.2.2.2.2]; exact top
  have high := flush_value_bounded (mid.regs.get .r14) (mid.regs.get .r15) mid.flags.cf mid.flags.of bound
  rw [col.2.2.2.2.2.2.2.2.2] at high
  have keep := frame.2.2.2.2.2.2
  rw [poolMulBody, Crypto.BlsFpMul.X86_64.execute_append]
  change pack (allValues out) = _
  simp only [allValues, values, List.cons_append, List.nil_append, pack]
  rw [keep .r8 (by decide) (by decide) (by decide), keep .r9 (by decide) (by decide) (by decide),
      keep .r10 (by decide) (by decide) (by decide), keep .r11 (by decide) (by decide) (by decide),
      keep .r12 (by decide) (by decide) (by decide), keep .r13 (by decide) (by decide) (by decide),
      frame.1, frame.2.1, col.2.2.2.2.2.2.2.2.2]
  simp only [values, pack] at bridge
  norm_num [wordRadix] at bridge high ⊢
  nlinarith


theorem pool_body_frame (s : Cpu) (start width : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (start + 146 + width))
    (fits : start + 260 + width ≤ Standard.x86ADXModulusOffset + 40) :
    let out := execute (poolMulBody start width) s
    out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rdx = s.regs.get .rdx ∧
    out.regs.get .rsi = s.regs.get .rsi ∧ out.regs.get .rbx = s.regs.get .rbx ∧
    out.regs.get .rsp = s.regs.get .rsp := by
  let mid := execute (poolColumns start width) s
  have col := pool_columns_effect s start width base live pc fits
  have frame := flush_effect mid col.2.2.2.2.1
  rw [poolMulBody, Crypto.BlsFpMul.X86_64.execute_append]
  change (execute finishCarries mid).mem = s.mem ∧ _
  exact ⟨frame.2.2.2.2.1.trans col.2.2.2.1, frame.2.2.2.2.2.1,
    (frame.2.2.2.2.2.2 .rdx (by decide) (by decide) (by decide)).trans col.2.2.2.2.2.1,
    (frame.2.2.2.2.2.2 .rsi (by decide) (by decide) (by decide)).trans col.2.2.2.2.2.2.1,
    (frame.2.2.2.2.2.2 .rbx (by decide) (by decide) (by decide)).trans col.2.2.2.2.2.2.2.1,
    (frame.2.2.2.2.2.2 .rsp (by decide) (by decide) (by decide)).trans col.2.2.2.2.2.2.2.2.1⟩


theorem factor_values (s : Cpu) (start width : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (start + 133 + width))
    (fits : start + 144 + width ≤ Standard.x86ADXModulusOffset + 48) :
    allValues (execute (factorPrefix start width) s) = allValues s := by
  have effect := factor_effect s start width base live pc fits
  have keep := effect.2.2.2.2.2.2.2
  simp only [allValues, values]
  rw [keep .r8 (by decide) (by decide), keep .r9 (by decide) (by decide),
      keep .r10 (by decide) (by decide), keep .r11 (by decide) (by decide),
      keep .r12 (by decide) (by decide), keep .r13 (by decide) (by decide),
      keep .r14 (by decide) (by decide), keep .r15 (by decide) (by decide)]

theorem top_bound (s : Cpu) (bound : pack (allValues s) < 2 * wordRadix ^ 7) :
    (s.regs.get .r15).toNat < wordRadix - 2 := by
  have length : (values s).length = 7 := rfl
  rw [allValues, Crypto.Kzg.FrMul.pack_append, length] at bound
  simp only [pack, Nat.mul_zero, Nat.add_zero] at bound
  norm_num [wordRadix] at bound ⊢
  omega


end Crypto.BlsFpMul.X86_64.ADX
