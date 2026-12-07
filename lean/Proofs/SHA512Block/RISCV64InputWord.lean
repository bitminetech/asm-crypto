import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64InputByte

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr Memory CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open EthLib.Base.ByteOrder (ofBE)

def byteBackEdge : Op := scalar (.branch .ne 29 0 (-14#64)) 4

def byteIteration : List Op := absorbByteCode ++ [byteBackEdge]

def byteImage := (Crypto.SHA512Blocks.Image.RISCV64.drop 20).take 6

set_option maxRecDepth 8192 in
theorem byteIteration_decodes : byteImage.mapM decodeChunk = some byteIteration := by
  decide +kernel

def inputBytes (m : Memory) (a : Addr) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofBitVec (m.read8 a) :: inputBytes m (a + 1#64) n

def runInputBytes : Nat → CPU → CPU
  | 0, s => s
  | n + 1, s => runInputBytes n (execute byteIteration s)

private theorem byteBackEdge_shape (s : CPU) (n : Nat)
    (count : s.reg 29#5 = BitVec.ofNat 64 n) (fit : n < 8) :
    byteBackEdge.step s =
      if n = 0 then s.advance 4 else {s with pc := s.pc - 14#64} := by
  have eqZero : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    rfl
  have nil : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  by_cases last : n = 0 <;>
    simp [byteBackEdge, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken,
      count, nil, eqZero, last, BitVec.sub_eq_add_neg]

theorem byteBackEdge_view (s : CPU) (n : Nat)
    (count : s.reg 29#5 = BitVec.ofNat 64 n) (fit : n < 8) :
    let out := byteBackEdge.step s
    (∀ r, out.reg r = s.reg r) ∧ out.mem = s.mem ∧
      out.pc = s.pc + (if n = 0 then 4#64 else -14#64) := by
  dsimp only
  rw [byteBackEdge_shape s n count fit]
  by_cases last : n = 0
  · simp only [if_pos last]
    exact ⟨fun _ => rfl, rfl, rfl⟩
  · simp only [if_neg last]
    exact ⟨fun _ => rfl, True.intro, by simp [BitVec.sub_eq_add_neg]⟩

attribute [local irreducible] absorbByteCode

theorem byteIteration_effect (s : CPU) (n : Nat) (fit : n < 8)
    (count : s.reg 29#5 = BitVec.ofNat 64 (n + 1)) :
    let out := execute byteIteration s
    out.reg 5#5 = appendByte (s.reg 5#5) (s.mem.read8 (s.reg 11#5)) ∧
      out.reg 11#5 = s.reg 11#5 + 1#64 ∧ out.reg 29#5 = BitVec.ofNat 64 n ∧
      out.mem = s.mem ∧ out.pc = s.pc + (if n = 0 then 18#64 else 0#64) := by
  let before := execute absorbByteCode s
  have ran := absorbByte_effect s
  have val : before.reg 29#5 = BitVec.ofNat 64 n := by
    rw [ran.2.2.1, count, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 n)]
    change (1#64 + BitVec.ofNat 64 n) - 1#64 = _
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have path : execute byteIteration s = byteBackEdge.step before := by
    rw [byteIteration, execute_append]
    rfl
  dsimp only
  rw [path]
  obtain ⟨regs, mem, endPC⟩ := byteBackEdge_view before n val fit
  refine ⟨(regs _).trans ran.1, (regs _).trans ran.2.1, (regs _).trans val,
    mem.trans ran.2.2.2.1, ?_⟩
  rw [endPC, show before.pc = _ from ran.2.2.2.2, BitVec.add_assoc]
  by_cases last : n = 0 <;> simp [last]

attribute [local irreducible] byteIteration

theorem runInputBytes_effect (n : Nat) (s : CPU) (fit : n ≤ 8)
    (count : s.reg 29#5 = BitVec.ofNat 64 n) (earlier : List UInt8)
    (acc : s.reg 5#5 = BitVec.ofNat 64 (ofBE earlier)) :
    let out := runInputBytes n s
    out.reg 5#5 = BitVec.ofNat 64 (ofBE (earlier ++ inputBytes s.mem (s.reg 11#5) n)) ∧
      out.reg 11#5 = s.reg 11#5 + BitVec.ofNat 64 n ∧
      out.reg 29#5 = 0#64 ∧ out.mem = s.mem ∧ out.pc = s.pc + (if n = 0 then 0#64 else 18#64) := by
  induction n generalizing s earlier with
  | zero => simpa [runInputBytes, inputBytes] using And.intro acc count
  | succ n ih =>
    let next := execute byteIteration s
    let byte := UInt8.ofBitVec (s.mem.read8 (s.reg 11#5))
    obtain ⟨word, pointer, left, memory, pc⟩ := byteIteration_effect s n (by omega) count
    have appended : next.reg 5#5 = BitVec.ofNat 64 (ofBE (earlier ++ [byte])) := by
      rw [word, acc]
      exact appendByte_code earlier byte
    have tail := ih next (by omega) left (earlier ++ [byte]) appended
    change (runInputBytes n next).reg 5#5 = _ ∧ (runInputBytes n next).reg 11#5 = _ ∧
      (runInputBytes n next).reg 29#5 = _ ∧ (runInputBytes n next).mem = _ ∧
      (runInputBytes n next).pc = _
    refine ⟨?_, ?_, tail.2.2.1, tail.2.2.2.1.trans memory, ?_⟩
    · rw [tail.1, memory, pointer, List.append_assoc]
      rfl
    · rw [tail.2.1, pointer, BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]
    · rw [tail.2.2.2.2, pc]
      by_cases last : n = 0 <;> simp [last]

end Crypto.SHA512Block.RISCV64
