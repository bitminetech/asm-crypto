import Proofs.AES128GCMAD.Code
import Proofs.AES128CTR.RISCV64Fragments
import Proofs.AES128CTR.RISCV64Transpose

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants decodeChunk runDecoded run_append data_grants_append)
open Crypto.Keccak256 (byteLength decodeSequence)

def tagScalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

private def loadByte (dst : Reg) (index : Nat) : Op :=
  tagScalar (.load .byte dst 7#5 (BitVec.ofNat 64 index)) 4

private def appendByte (index : Nat) : List Op :=
  [tagScalar (.slli 28#5 28#5 8#6) 2, loadByte 31#5 index, tagScalar (.or 28#5 28#5 31#5) 4]

private def indices (base : Nat) : List Nat :=
  [base + 6, base + 5, base + 4, base + 3, base + 2, base + 1, base]

def loadTagWord (base : Nat) : List Op := loadByte 28#5 (base + 7) :: (indices base).flatMap appendByte

private def decoded := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem tag_load_layout :
    (decoded.map fun entries => (entries.filter fun item => 0x1b4 ≤ item.1 && item.1 < 0x1fe).map Prod.snd) =
      some (loadTagWord 0) ∧
    (decoded.map fun entries => (entries.filter fun item => 0x202 ≤ item.1 && item.1 < 0x24c).map Prod.snd) =
      some (loadTagWord 8) := by
  decide +kernel

private def readByte (s : CPU) (index : Nat) : Addr :=
  (s.mem.read8 (s.reg 7#5 + BitVec.ofNat 64 index)).zeroExtend 64

private theorem append_byte_effect (s : CPU) (index : Nat) :
    let out := runDecoded (appendByte index) s
    out.reg 28#5 = (s.reg 28#5 <<< 8) ||| readByte s index ∧ out.mem = s.mem ∧
      (∀ r : Reg, r ≠ 28#5 → r ≠ 31#5 → out.reg r = s.reg r) ∧ out.pc = s.pc + 10#64 := by
  have transition : runDecoded (appendByte index) s =
      (((s.advance 2).put 28#5 (s.reg 28#5 <<< 8)).advance 4 |>.put 31#5 (readByte s index) |>.advance 4).put
        28#5 ((s.reg 28#5 <<< 8) ||| readByte s index) := by
    simp (config := {decide := true}) [runDecoded, appendByte, loadByte, tagScalar, Op.step, readByte,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load]
  dsimp only
  rw [transition]
  simp (config := {decide := true}) [BitVec.add_assoc]
  intro r data scratch
  by_cases zero : r = 0#5
  · subst r
    rfl
  · simp [data, scratch, zero]

private theorem append_bytes_effect (s : CPU) (positions : List Nat) :
    let out := runDecoded (positions.flatMap appendByte) s
    out.reg 28#5 = positions.foldl (fun (acc : Addr) i => (acc <<< 8) ||| readByte s i) (s.reg 28#5) ∧
      out.mem = s.mem ∧ (∀ r : Reg, r ≠ 28#5 → r ≠ 31#5 → out.reg r = s.reg r) ∧
      out.pc = s.pc + BitVec.ofNat 64 (10 * positions.length) := by
  induction positions generalizing s with
  | nil => exact ⟨rfl, rfl, fun _ _ _ => rfl, (BitVec.add_zero _).symm⟩
  | cons index tail ih =>
    let next := runDecoded (appendByte index) s
    obtain ⟨value, memory, registers, pc⟩ := append_byte_effect s index
    obtain ⟨result, outMemory, outRegs, outPC⟩ := ih next
    have same (i : Nat) : readByte next i = readByte s i := by
      change next.mem = s.mem at memory
      rw [readByte, readByte, memory, registers 7#5 (by decide) (by decide)]
    simp only [List.flatMap_cons, run_append, List.foldl_cons, List.length_cons]
    refine ⟨?_, outMemory.trans memory, fun r rd rt => (outRegs r rd rt).trans (registers r rd rt), ?_⟩
    · rw [result, value]
      simp only [same]
    · rw [outPC, pc, Nat.mul_succ, BitVec.ofNat_add]
      exact (BitVec.add_assoc _ _ _).trans (congrArg (s.pc + ·) (BitVec.add_comm _ _))

private theorem pack_le (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) :
    (((((((b7.zeroExtend 64 <<< 8 ||| b6.zeroExtend 64) <<< 8 ||| b5.zeroExtend 64)
      <<< 8 ||| b4.zeroExtend 64) <<< 8 ||| b3.zeroExtend 64) <<< 8 ||| b2.zeroExtend 64)
      <<< 8 ||| b1.zeroExtend 64) <<< 8 ||| b0.zeroExtend 64) = b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 := by
  simp only [BitVec.zeroExtend, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]

private theorem read_packed_word (s : CPU) (base : Nat) :
    (indices base).foldl (fun (acc : Addr) i => (acc <<< 8) ||| readByte s i) (readByte s (base + 7)) =
      s.mem.read64 (s.reg 7#5 + BitVec.ofNat 64 base) := by
  simp only [indices, List.foldl_cons, List.foldl_nil, readByte, Arm64.Memory.read64, BitVec.ofNat_add,
    ← BitVec.add_assoc, BitVec.add_zero]
  exact pack_le _ _ _ _ _ _ _ _

set_option maxRecDepth 5000 in
theorem load_tag_word_effect (s : CPU) (base : Nat) :
    let out := runDecoded (loadTagWord base) s
    out.reg 28#5 = s.mem.read64 (s.reg 7#5 + BitVec.ofNat 64 base) ∧ out.mem = s.mem ∧
      (∀ r : Reg, r ≠ 28#5 → r ≠ 31#5 → out.reg r = s.reg r) ∧ out.pc = s.pc + 74#64 := by
  let initial := (s.advance 4).put 28#5 (readByte s (base + 7))
  have first : (loadByte 28#5 (base + 7)).step s = initial := by
    simp [loadByte, readByte, tagScalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Width.load, initial]
  have keep (r : Reg) (other : r ≠ 28#5) : initial.reg r = s.reg r := by
    by_cases zero : r = 0#5
    · subst r; rfl
    · simp [initial, zero, other]
  have same (i : Nat) : readByte initial i = readByte s i := by
    rw [readByte, readByte, keep 7#5 (by decide)]
    rfl
  have initialValue : initial.reg 28#5 = readByte s (base + 7) := by
    simp (config := {decide := true}) [initial]
  have shape : runDecoded (loadTagWord base) s = runDecoded ((indices base).flatMap appendByte) initial := by
    simp only [loadTagWord, runDecoded, List.foldl_cons, first]
  obtain ⟨value, memory, registers, pc⟩ := append_bytes_effect initial (indices base)
  dsimp only
  rw [shape]
  refine ⟨?_, memory, fun r rd rt => (registers r rd rt).trans (keep r rd), ?_⟩
  · rw [value, initialValue]
    simpa only [same] using read_packed_word s base
  · rw [pc]
    change s.pc + 4#64 + 70#64 = _
    simp [BitVec.add_assoc]

def permittedTagByte (s : CPU) (i : Nat) : Prop :=
  (Access.read (s.reg 7#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true

private theorem load_byte_grant (s : CPU) (dst : Reg) (i : Nat) (allowed : permittedTagByte s i) :
    ((loadByte dst i).accesses s |>.drop 1).all (Access.permitted s.mem) = true := by
  change ((Access.read (s.reg 7#5 + BitVec.ofNat 64 i) .byte).permitted s.mem && true) = true
  simpa only [Bool.and_true] using allowed

private theorem append_byte_grants (s : CPU) (i : Nat) (allowed : permittedTagByte s i) :
    DataGrants (appendByte i) s := by
  let shifted := (tagScalar (.slli 28#5 28#5 8#6) 2).step s
  refine ⟨rfl, load_byte_grant shifted 31#5 i ?_, rfl, trivial⟩
  have effect : shifted = (s.advance 2).put 28#5 (s.reg 28#5 <<< 8) := rfl
  unfold permittedTagByte at *
  rw [effect, Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide), Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
  exact allowed

private theorem append_bytes_grants (s : CPU) (positions : List Nat)
    (allowed : ∀ i ∈ positions, permittedTagByte s i) : DataGrants (positions.flatMap appendByte) s := by
  induction positions generalizing s with
  | nil => trivial
  | cons i tail ih =>
    simp only [List.flatMap_cons, data_grants_append]
    refine ⟨append_byte_grants s i (allowed i (.head _)), ih _ ?_⟩
    intro k inTail
    obtain ⟨_, memory, registers, _⟩ := append_byte_effect s i
    unfold permittedTagByte
    rw [memory, registers 7#5 (by decide) (by decide)]
    exact allowed k (.tail i inTail)

theorem load_tag_word_grants (s : CPU) (base : Nat)
    (allowed : ∀ i, base ≤ i → i < base + 8 → permittedTagByte s i) : DataGrants (loadTagWord base) s := by
  let first := (loadByte 28#5 (base + 7)).step s
  refine ⟨load_byte_grant s 28#5 _ (allowed _ (by omega) (by omega)), append_bytes_grants first _ ?_⟩
  intro i member
  have read : first = (s.advance 4).put 28#5 (readByte s (base + 7)) := rfl
  unfold permittedTagByte
  rw [read, Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide), Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
  apply allowed
  all_goals
    simp only [indices, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Crypto.AES128GCMAD.RISCV64
