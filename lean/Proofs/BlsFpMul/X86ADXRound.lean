import Proofs.BlsFpMul.X86ADXWalk
import Proofs.BlsFpMul.X86StandardRound

namespace Crypto.BlsFpMul.X86_64.ADX

open X86
open Crypto.Poly1305 (Word)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul (pack wordRadix)

def correctionProduct (start width : Nat) := factorPrefix start width ++ poolMulBody start width

private theorem factor_value (s : Cpu) (base : Word)
    (inverse : constantWord s base 48 = BitVec.ofNat 64 negInverse) :
    (s.regs.get .r8 * constantWord s base 48).toNat = correctionWord (pack (allValues s)) := by
  have low : pack (allValues s) % wordRadix = (s.regs.get .r8).toNat := by
    change ((s.regs.get .r8).toNat + wordRadix * pack ((allValues s).drop 1)) % wordRadix = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.regs.get .r8).isLt]
  have small : negInverse < 2 ^ 64 := by decide +kernel
  rw [inverse, correctionWord, low, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
theorem correction_product_value (s : Cpu) (start width : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (start + 133 + width))
    (fits : start + 260 + width ≤ Standard.x86ADXModulusOffset + 40)
    (inverse : constantWord s base 48 = BitVec.ofNat 64 negInverse)
    (pool : pack (poolOperands s base) = Crypto.BlsFpNeg.modulus)
    (bounded : pack (allValues s) < 2 * wordRadix ^ 7) :
    pack (allValues (execute (correctionProduct start width) s)) = pack (allValues s) +
      correctionWord (pack (allValues s)) * Crypto.BlsFpNeg.modulus := by
  let mid := execute (factorPrefix start width) s
  have f := factor_effect s start width base live pc (by omega)
  have words := factor_values s start width base live pc (by omega)
  have small : (mid.regs.get .r15).toNat < wordRadix - 2 := by
    rw [f.2.2.2.2.2.2.2 .r15 (by decide) (by decide)]
    exact top_bound s bounded
  have sameMem : mid.mem = s.mem := f.2.2.2.2.1
  have samePool : poolOperands mid base = poolOperands s base := by
    simp [poolOperands, constantWord, sameMem]
  have prod := pool_body_value mid start width base f.2.2.2.2.2.1 f.2.2.2.2.2.2.1 fits small f.2.2.1 f.2.2.2.1
  rw [correctionProduct, Crypto.BlsFpMul.X86_64.execute_append]
  change pack (allValues (execute (poolMulBody start width) mid)) = _
  rw [prod, words, f.1, factor_value s base inverse, samePool, pool]


def shiftBody : List Instr := [Crypto.BlsFpMul.X86_64.mov .r8 .r9,
  Crypto.BlsFpMul.X86_64.mov .r9 .r10, Crypto.BlsFpMul.X86_64.mov .r10 .r11,
  Crypto.BlsFpMul.X86_64.mov .r11 .r12, Crypto.BlsFpMul.X86_64.mov .r12 .r13,
  Crypto.BlsFpMul.X86_64.mov .r13 .r14, Crypto.BlsFpMul.X86_64.mov .r14 .r15]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem shift_effect (s : Cpu) (live : s.ms = none) :
    let out := execute shiftBody s
    values out = (allValues s).drop 1 ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.regs.get .rsi = s.regs.get .rsi ∧ out.regs.get .rbx = s.regs.get .rbx ∧
    out.regs.get .rsp = s.regs.get .rsp := by
  change let out := execute [Crypto.Poly1305.X86_64.move .r8 .r9,
    Crypto.Poly1305.X86_64.move .r9 .r10, Crypto.Poly1305.X86_64.move .r10 .r11,
    Crypto.Poly1305.X86_64.move .r11 .r12, Crypto.Poly1305.X86_64.move .r12 .r13,
    Crypto.Poly1305.X86_64.move .r13 .r14, Crypto.Poly1305.X86_64.move .r14 .r15] s
    values out = (allValues s).drop 1 ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.regs.get .rsi = s.regs.get .rsi ∧ out.regs.get .rbx = s.regs.get .rbx ∧
    out.regs.get .rsp = s.regs.get .rsp
  simp only [execute, List.foldl_cons, List.foldl_nil, Crypto.Poly1305.X86_64.move_effect, live]
  simp (config := {decide := true}) [Crypto.Poly1305.X86_64.move_effect, live, Cpu.setReg, Cpu.setRip,
    Cpu.getReg, Regs.get_set_same, Regs.get_set_ne, values, allValues]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem correction_value (s : Cpu) (start width : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (start + 133 + width))
    (fits : start + 260 + width ≤ Standard.x86ADXModulusOffset + 40)
    (inverse : constantWord s base 48 = BitVec.ofNat 64 negInverse)
    (pool : pack (poolOperands s base) = Crypto.BlsFpNeg.modulus)
    (bounded : pack (allValues s) < 2 * wordRadix ^ 7) :
    pack (values (execute (correctionBody start width) s)) =
      (pack (allValues s) + correctionWord (pack (allValues s)) * Crypto.BlsFpNeg.modulus) / wordRadix := by
  let first := execute (factorPrefix start width) s
  let mid := execute (correctionProduct start width) s
  have f := factor_effect s start width base live pc (by omega)
  have frame := pool_body_frame first start width base f.2.2.2.2.2.1 f.2.2.2.2.2.2.1 fits
  have liveMid : mid.ms = none := by
    dsimp [mid, correctionProduct]
    rw [Crypto.BlsFpMul.X86_64.execute_append]
    exact frame.2.1
  have shift := shift_effect mid liveMid
  have shape : correctionBody start width = correctionProduct start width ++ shiftBody := by
    simp [correctionProduct, factorPrefix, poolMulBody, poolColumns, correctionBody,
      shiftBody, column, List.append_assoc]
  rw [shape, Crypto.BlsFpMul.X86_64.execute_append, shift.1, Crypto.Kzg.FrMul.pack_drop_low,
    correction_product_value s start width base live pc fits inverse pool bounded]


def roundPrefix (off width : Nat) : List Instr :=
  [Crypto.Poly1305.X86_64.loadWord .rdx .rbx off width, Crypto.Kzg.FrMul.X86_64.clear .r15]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem round_prefix_effect (s : Cpu) (off width : Nat) (live : s.ms = none) :
    let out := execute (roundPrefix off width) s
    out.regs.get .rdx = Crypto.Kzg.FrMul.X86_64.inputWord s .rbx off ∧
    out.regs.get .r15 = 0#64 ∧ out.flags.cf = false ∧ out.flags.of = false ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + BitVec.ofNat 64 (width + 3) ∧
    values out = values s ∧ operands out = operands s ∧
    out.regs.get .rsi = s.regs.get .rsi ∧ out.regs.get .rbx = s.regs.get .rbx ∧
    out.regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [roundPrefix, execute,
    Crypto.Poly1305.X86_64.load_word_effect, Crypto.Kzg.FrMul.X86_64.clear_effect,
    Crypto.Kzg.FrMul.X86_64.inputWord, live, Regs.get_set_same, Regs.get_set_ne,
    Flags.logic, values, operands, BitVec.add_assoc, ← BitVec.ofNat_add]


set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem round_value (s : Cpu) (off width start : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 start)
    (fits : start + 260 + width ≤ Standard.x86ADXModulusOffset + 40)
    (inverse : constantWord s base 48 = BitVec.ofNat 64 negInverse)
    (pool : pack (poolOperands s base) = Crypto.BlsFpNeg.modulus)
    (bounded : pack (values s) < Crypto.BlsFpMul.radix + Crypto.BlsFpNeg.modulus) :
    pack (values (execute (round off width start) s)) =
      Crypto.BlsFpMul.step (pack (operands s)) (pack (values s))
        (Crypto.Kzg.FrMul.X86_64.inputWord s .rbx off).toNat := by
  let prep := execute (roundPrefix off width) s
  let acc := execute productBody prep
  have setup := round_prefix_effect s off width live
  have body := product_body_frame prep setup.2.2.2.2.2.1
  have position : acc.rip = base + BitVec.ofNat 64 (start + 133 + width) := by
    rw [product_pc prep setup.2.2.2.2.2.1, setup.2.2.2.2.2.2.1, pc,
      BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2 <;> omega
  have packed : pack (allValues acc) = pack (values s) +
      (Crypto.Kzg.FrMul.X86_64.inputWord s .rbx off).toNat * pack (operands s) := by
    rw [product_body_value prep setup.2.2.2.2.2.1 setup.2.1 setup.2.2.1 setup.2.2.2.1,
      setup.2.2.2.2.2.2.2.1, setup.1, setup.2.2.2.2.2.2.2.2.1]
  have left : pack (operands s) < Crypto.BlsFpMul.radix := Crypto.Kzg.FrMul.pack_lt (operands s)
  have right : (Crypto.Kzg.FrMul.X86_64.inputWord s .rbx off).toNat < wordRadix :=
    (Crypto.Kzg.FrMul.X86_64.inputWord s .rbx off).isLt
  have limit := intermediate_bound _ _ _ left bounded right
  have small : pack (allValues acc) < 2 * wordRadix ^ 7 := by
    rw [packed]
    have extent : Crypto.BlsFpMul.radix * wordRadix = wordRadix ^ 7 := by decide +kernel
    rw [Nat.mul_assoc, extent] at limit
    nlinarith
  have mem : acc.mem = s.mem := body.1.trans setup.2.2.2.2.1
  have same : constantWord acc base = constantWord s base := by
    funext off
    simp [constantWord, mem]
  have readyInverse : constantWord acc base 48 = BitVec.ofNat 64 negInverse := by rw [same]; exact inverse
  have readyPool : pack (poolOperands acc base) = Crypto.BlsFpNeg.modulus := by
    simpa [poolOperands, same] using pool
  have done := correction_value acc start width base body.2.1 position fits readyInverse readyPool small
  have shape : round off width start = roundPrefix off width ++ productBody ++ correctionBody start width := by rfl
  rw [shape, Crypto.BlsFpMul.X86_64.execute_append, Crypto.BlsFpMul.X86_64.execute_append]
  change pack (values (execute (correctionBody start width) acc)) = _
  rw [done, packed]
  simp [Crypto.BlsFpMul.step, Nat.mul_comm]


theorem shift_pc (s : Cpu) (live : s.ms = none) :
    (execute shiftBody s).rip = s.rip + 21#64 := by
  have f := shift_effect s live
  rw [walk_pc _ _ (by decide +kernel) f.2.2.1]
  rfl

structure RoundFrame (s out : Cpu) (base : Word) (next : Nat) : Prop where
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = base + BitVec.ofNat 64 next
  rsi : out.regs.get .rsi = s.regs.get .rsi
  rbx : out.regs.get .rbx = s.regs.get .rbx
  rsp : out.regs.get .rsp = s.regs.get .rsp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem round_frame (s : Cpu) (off width start : Nat) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 start)
    (fits : start + 260 + width ≤ Standard.x86ADXModulusOffset + 40) :
    RoundFrame s (execute (round off width start) s) base (start + 316 + width) := by
  let prep := execute (roundPrefix off width) s
  let acc := execute productBody prep
  let fact := execute (factorPrefix start width) acc
  let prod := execute (poolMulBody start width) fact
  let out := execute shiftBody prod
  have setup := round_prefix_effect s off width live
  have b := product_body_frame prep setup.2.2.2.2.2.1
  have apos : acc.rip = base + BitVec.ofNat 64 (start + 133 + width) := by
    rw [product_pc prep setup.2.2.2.2.2.1, setup.2.2.2.2.2.2.1, pc,
      BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2 <;> omega
  have f := factor_effect acc start width base b.2.1 apos (by omega)
  have p := pool_body_frame fact start width base f.2.2.2.2.2.1 f.2.2.2.2.2.2.1 fits
  have shift := shift_effect prod p.2.1
  have ppos : prod.rip = base + BitVec.ofNat 64 (start + 295 + width) := by
    rw [pool_pc fact start width base f.2.2.2.2.2.1 f.2.2.2.2.2.2.1 fits,
      f.2.2.2.2.2.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2 <;> omega
  have opos : out.rip = base + BitVec.ofNat 64 (start + 316 + width) := by
    rw [shift_pc prod p.2.1, ppos, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2 <;> omega
  have shape : round off width start = roundPrefix off width ++ productBody ++
      (factorPrefix start width ++ poolMulBody start width ++ shiftBody) := by
    simp [round, roundPrefix, factorPrefix, poolMulBody, poolColumns, correctionBody, shiftBody,
      column, List.append_assoc]
  rw [shape, Crypto.BlsFpMul.X86_64.execute_append, Crypto.BlsFpMul.X86_64.execute_append,
    Crypto.BlsFpMul.X86_64.execute_append, Crypto.BlsFpMul.X86_64.execute_append]
  change RoundFrame s out base _
  refine ⟨?_, shift.2.2.1, opos, ?_, ?_, ?_⟩
  · exact shift.2.1.trans (p.1.trans (f.2.2.2.2.1.trans (b.1.trans setup.2.2.2.2.1)))
  · exact shift.2.2.2.1.trans (p.2.2.2.1.trans ((f.2.2.2.2.2.2.2 .rsi (by decide) (by decide)).trans (b.2.2.2.1.trans setup.2.2.2.2.2.2.2.2.2.1)))
  · exact shift.2.2.2.2.1.trans (p.2.2.2.2.1.trans ((f.2.2.2.2.2.2.2 .rbx (by decide) (by decide)).trans (b.2.2.2.2.1.trans setup.2.2.2.2.2.2.2.2.2.2.1)))
  · exact shift.2.2.2.2.2.trans (p.2.2.2.2.2.trans ((f.2.2.2.2.2.2.2 .rsp (by decide) (by decide)).trans (b.2.2.2.2.2.trans setup.2.2.2.2.2.2.2.2.2.2.2)))

end Crypto.BlsFpMul.X86_64.ADX
