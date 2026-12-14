import Proofs.AES128CTR.X86Code
import Proofs.AES128CTR.Mix
import Proofs.Poly1305.X86MacFragments

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

private def ripLiteral (disp : Val) : Operand := .mem {ripRel := true, disp := disp}

def shiftRowLiteral (i : Fin 6) : Val :=
  (#v[0x0222022202220222#64, 0x2000200020002000#64, 0x0044004400440044#64,
    0x4400440044004400#64, 0x0008000800080008#64, 0x8880888088808880#64]).get i

private def shiftAmount (i : Fin 6) : BitVec 8 := (#v[4#8, 12#8, 8#8, 8#8, 12#8, 4#8]).get i
private def shiftLeft (i : Fin 6) : Bool := i.val % 2 = 1
private def shiftDisplacement (i : Fin 6) : Val :=
  BitVec.ofNat 64 (literalsOffset + 8 * i.val - (mixOffset + 0x17 + 17 * i.val + 14))

def rowZeroCode : List Instr :=
  [⟨.mov .q (.reg .r9) (ripLiteral 0x2a4#64), 7⟩, ⟨.bin .and .q (.reg .r9) (.reg .r8), 3⟩]

def rowTermCode (i : Fin 6) : List Instr :=
  [move .rax .r8,
    ⟨.shift (if shiftLeft i then .shl else .shr) .q (.reg .rax) (.imm8 (shiftAmount i)), 4⟩,
    ⟨.bin .and .q (.reg .rax) (ripLiteral (shiftDisplacement i)), 7⟩,
    ⟨.bin .or .q (.reg .r9) (.reg .rax), 3⟩]

theorem row_zero_bound :
    (((mixInstructions.drop 1).drop 3).take 2).mapM decodeChunk = some rowZeroCode ∧
    BitVec.ofNat 64 (mixOffset + 0xd + 7) + 0x2a4#64 = BitVec.ofNat 64 (literalsOffset + 96) := by
  decide +kernel

theorem row_term_bound (i : Fin 6) :
    (((mixInstructions.drop 1).drop (5 + 4 * i.val)).take 4).mapM decodeChunk = some (rowTermCode i) ∧
    BitVec.ofNat 64 (mixOffset + 0x17 + 17 * i.val + 14) + shiftDisplacement i =
      BitVec.ofNat 64 (literalsOffset + 8 * i.val) := by
  fin_cases i <;> decide +kernel

structure ShiftRowsLiterals (base : Val) (m : Mem) : Prop where
  zero : m.readSize .q (base + BitVec.ofNat 64 (literalsOffset + 96)) = 0x1111111111111111#64
  shifted : ∀ i : Fin 6, m.readSize .q (base + BitVec.ofNat 64 (literalsOffset + 8 * i.val)) = shiftRowLiteral i

def rowTerm (i : Fin 6) (word : Val) : Val :=
  (if shiftLeft i then word <<< (shiftAmount i).toNat else word >>> (shiftAmount i).toNat) &&& shiftRowLiteral i

structure ShiftRowsFrame (s out : Cpu) : Prop where
  regs : ∀ r, r ≠ .rax → r ≠ .r9 → out.regs.get r = s.regs.get r
  mem : out.mem = s.mem
  active : out.ms = none

theorem ShiftRowsFrame.trans {a b c : Cpu} (ab : ShiftRowsFrame a b) (bc : ShiftRowsFrame b c) :
    ShiftRowsFrame a c := ⟨fun r scratch output => (bc.regs r scratch output).trans (ab.regs r scratch output),
      bc.mem.trans ab.mem, bc.active⟩

theorem row_zero_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (mixOffset + 0xd)) (literals : ShiftRowsLiterals base s.mem) :
    let out := execute rowZeroCode s
    out.regs.get .r9 = s.regs.get .r8 &&& 0x1111111111111111#64 ∧
      ShiftRowsFrame s out ∧ out.rip = base + BitVec.ofNat 64 (mixOffset + 0x17) := by
  have addr : s.rip + 7#64 + 0x2a4#64 = base + BitVec.ofNat 64 (literalsOffset + 96) := by
    simpa only [pc, BitVec.ofNat_add, BitVec.add_assoc] using congrArg (base + ·) row_zero_bound.2
  simp only [execute, rowZeroCode, ripLiteral, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .r9 _ live rfl]
  rw [step_and_reg_reg .q .r9 .r8 (by exact live)]
  simp (config := {decide := true}) only [Cpu.getReg, Ea.addr, Ea.offset, Value.writeView_q,
    Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, if_true, if_false, addr, literals.zero]
  refine ⟨BitVec.and_comm _ _, ⟨?_, rfl, live⟩, ?_⟩
  · intro r _ output
    rw [Regs.get_set_ne _ _ _ _ output.symm, Regs.get_set_ne _ _ _ _ output.symm]
  · rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

set_option maxRecDepth 4096 in
theorem row_term_effect (s : Cpu) (base : Val) (i : Fin 6) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (mixOffset + 0x17 + 17 * i.val))
    (literals : ShiftRowsLiterals base s.mem) :
    let out := execute (rowTermCode i) s
    out.regs.get .r9 = s.regs.get .r9 ||| rowTerm i (s.regs.get .r8) ∧
      ShiftRowsFrame s out ∧ out.rip = s.rip + 17#64 := by
  have count : ∀ j : Fin 6, Flags.shiftCount .q (shiftAmount j) ≠ 0 ∧
      Flags.shiftCount .q (shiftAmount j) = (shiftAmount j).toNat := by decide +kernel
  have address : s.rip + 14#64 + shiftDisplacement i = base + BitVec.ofNat 64 (literalsOffset + 8 * i.val) := by
    simpa only [pc, BitVec.ofNat_add, BitVec.add_assoc] using congrArg (base + ·) (row_term_bound i).2
  simp only [rowTermCode, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect s .rax .r8 live, step_shift_reg_nonzero _ .q .rax _ (by exact live) (count i).1]
  rw [step_and_reg_op .q .rax false (ripLiteral (shiftDisplacement i)) (by exact live) rfl]
  rw [step_or_reg_reg .q .r9 .rax (by exact live)]
  refine ⟨?_, ⟨?_, rfl, live⟩, ?_⟩
  · have target : s.rip + (14#64 + shiftDisplacement i) = base + BitVec.ofNat 64 (literalsOffset + 8 * i.val) := by
      rw [← BitVec.add_assoc]
      exact address
    cases direction : shiftLeft i <;>
      simp (config := {decide := true}) [direction, ripLiteral, Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset,
        Value.writeView_q, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, rowTerm, (count i).2,
        BitVec.add_assoc, target, literals.shifted i]
  · intro r scratch output
    have a (rs : Regs) (word : Val) := Regs.get_set_ne rs .rax r word scratch.symm
    have d (rs : Regs) (word : Val) := Regs.get_set_ne rs .r9 r word output.symm
    simp only [a, d]
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]

def rowTerms : Nat → List Instr
  | 0 => []
  | n + 1 => rowTerms n ++ (if h : n < 6 then rowTermCode ⟨n, h⟩ else [])

def rowTermsValue (word : Val) : Nat → Val → Val
  | 0, acc => acc
  | n + 1, acc => rowTermsValue word n acc ||| (if h : n < 6 then rowTerm ⟨n, h⟩ word else 0#64)

private theorem rows_effect (s : Cpu) (base : Val) (n : Nat) (fit : n ≤ 6) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (mixOffset + 0x17)) (literals : ShiftRowsLiterals base s.mem) :
    let out := execute (rowTerms n) s
    out.regs.get .r9 = rowTermsValue (s.regs.get .r8) n (s.regs.get .r9) ∧
      ShiftRowsFrame s out ∧ out.rip = base + BitVec.ofNat 64 (mixOffset + 0x17 + 17 * n) := by
  induction n with
  | zero => exact ⟨rfl, ⟨fun _ _ _ => rfl, rfl, live⟩, pc⟩
  | succ n ih =>
    let before := execute (rowTerms n) s
    obtain ⟨value, frame, cursor⟩ := ih (by omega)
    let i : Fin 6 := ⟨n, by omega⟩
    have masks : ShiftRowsLiterals base before.mem := by rw [frame.mem]; exact literals
    obtain ⟨output, next, nextPC⟩ := row_term_effect before base i frame.active cursor masks
    have code : execute (rowTerms (n + 1)) s = execute (rowTermCode i) before := by
      simp only [rowTerms]
      rw [dif_pos (show n < 6 from i.isLt)]
      exact List.foldl_append
    dsimp only
    rw [code]
    refine ⟨?_, frame.trans next, ?_⟩
    · rw [output, value, frame.regs .r8 (by decide) (by decide), rowTermsValue, dif_pos i.isLt]
    · rw [nextPC, cursor, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_assoc]

def shiftRowsCode : List Instr := rowZeroCode ++ rowTerms 6

theorem shift_rows_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (mixOffset + 0xd)) (literals : ShiftRowsLiterals base s.mem) :
    let out := execute shiftRowsCode s
    out.regs.get .r9 = shiftRowsPlane (s.regs.get .r8) ∧ ShiftRowsFrame s out ∧
      out.rip = base + BitVec.ofNat 64 (mixOffset + 0x7d) := by
  let first := execute rowZeroCode s
  obtain ⟨val, frame, next⟩ := row_zero_effect s base live pc literals
  have masks : ShiftRowsLiterals base first.mem := by rw [frame.mem]; exact literals
  obtain ⟨result, after, cursor⟩ := rows_effect first base 6 (by decide) frame.active next masks
  have split : execute shiftRowsCode s = execute (rowTerms 6) first := List.foldl_append
  dsimp only
  rw [split]
  refine ⟨?_, frame.trans after, cursor⟩
  rw [result, val, frame.regs .r8 (by decide) (by decide)]
  rfl

end Crypto.AES128CTR.X86_64
