import Proofs.AES128GCMAE.RISCVInitialCode
import Proofs.ChaCha20.KernelBV

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)

def tagOperands : List Op :=
  [scalar (.load .double 5 2 768) 4, scalar (.load .double 6 2 776) 4, scalar (.load .double 7 2 720) 4,
    scalar (.load .double 28 2 728) 4, scalar (.xor 5 5 7) 4, scalar (.xor 6 6 28) 4, scalar (.add 7 23 22) 4]

def storeLeOctet (source : Reg) (off i : Nat) : List Op :=
  [scalar (.srli 31 source (BitVec.ofNat 6 (8 * i))) 4, scalar (.store .byte 31 7 (BitVec.ofNat 64 (off + i))) 4]

def storeLeWord (source : Reg) (off : Nat) : List Op :=
  scalar (.store .byte source 7 (BitVec.ofNat 64 off)) 4 ::
    (List.range' 1 7).flatMap (storeLeOctet source off)

def writeHeader : List Op :=
  [scalar (.addi 5 0 24) 2, scalar (.store .double 5 21 8) 4,
    scalar (.addi 5 22 16) 4, scalar (.store .double 5 21 16) 4, scalar (.addi 10 0 0) 2]

set_option maxRecDepth 11000 in
theorem rv_write_code :
    checkFragment 0x1a0 tagOperands = true ∧ checkFragment 0x1bc (storeLeWord 5 0) = true ∧
    checkFragment 0x1f8 (storeLeWord 6 8) = true ∧ checkFragment 0x234 writeHeader = true := by
  decide +kernel

def tagLow (s : CPU) : Addr := s.mem.read64 (s.reg 2#5 + 768#64) ^^^ s.mem.read64 (s.reg 2#5 + 720#64)
def tagHigh (s : CPU) : Addr := s.mem.read64 (s.reg 2#5 + 776#64) ^^^ s.mem.read64 (s.reg 2#5 + 728#64)

structure TagPrepared (s out : CPU) : Prop where
  pc : out.pc = s.pc + 28#64
  tagLow : out.reg 5#5 = tagLow s
  tagHigh : out.reg 6#5 = tagHigh s
  target : out.reg 7#5 = s.reg 23#5 + s.reg 22#5
  memory : out.mem = s.mem

attribute [local irreducible] Arm64.Memory.read64

set_option maxRecDepth 11000 in
theorem tag_operands_effect (s : CPU) : TagPrepared s (runDecoded tagOperands s) := by
  simp only [tagOperands, runDecoded, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    if_false, if_true, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [tagLow, tagHigh, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem tag_operands_keeps (s : CPU) (r : Reg)
    (notUsed : r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 28#5) :
    (runDecoded tagOperands s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op hit
  simp only [tagOperands, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro eq <;> have selected := (Option.some.inj eq).symm
  exacts [notUsed.1 selected, notUsed.2.1 selected, notUsed.2.2.1 selected, notUsed.2.2.2 selected,
    notUsed.1 selected, notUsed.2.1 selected, notUsed.2.2.1 selected]

structure LittleEndianStore (s out : CPU) (source : Reg) (off : Nat) : Prop where
  pc : out.pc = s.pc + 60#64
  memory : out.mem = s.mem.write64 (s.reg 7#5 + BitVec.ofNat 64 off) (s.reg source)

private theorem store_le_octet (s : CPU) (source : Reg) (off i : Nat) (fit : i < 8) :
    let out := runDecoded (storeLeOctet source off i) s
    out.mem = s.mem.write8 (s.reg 7#5 + BitVec.ofNat 64 (off + i)) ((s.reg source).extractLsb' (8 * i) 8) ∧
    out.pc = s.pc + 8#64 := by
  simp only [storeLeOctet, runDecoded, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, BitVec.add_assoc,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 6),
    BitVec.setWidth_ushiftRight_eq_extractLsb]
  rw [Nat.mod_eq_of_lt (by omega : 8 * i < 64)]

private theorem store_le_octet_keeps (s : CPU) (source r : Reg) (off i : Nat) (different : r ≠ 31#5) :
    (runDecoded (storeLeOctet source off i) s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op hit
  simp only [storeLeOctet, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact fun eq => different (Option.some.inj eq).symm
  · intro eq
    cases eq

private theorem store_le_tail (s : CPU) (source : Reg) (off : Nat) (indices : List Nat)
    (fit : ∀ i ∈ indices, i < 8) (sourceSafe : source ≠ 31#5) :
    let out := runDecoded (indices.flatMap (storeLeOctet source off)) s
    out.mem = indices.foldl (fun m i => m.write8 (s.reg 7#5 + BitVec.ofNat 64 (off + i))
      ((s.reg source).extractLsb' (8 * i) 8)) s.mem ∧ out.pc = s.pc + BitVec.ofNat 64 (8 * indices.length) := by
  induction indices generalizing s with
  | nil => simp [runDecoded]
  | cons i tail ih =>
    rw [List.flatMap_cons, Crypto.AES128CTR.RISCV64.run_append]
    let mid := runDecoded (storeLeOctet source off i) s
    have part := store_le_octet s source off i (fit i List.mem_cons_self)
    have ptr := store_le_octet_keeps s source 7#5 off i (by decide)
    have src := store_le_octet_keeps s source source off i sourceSafe
    have remaining := ih mid (fun j h => fit j (List.mem_cons_of_mem _ h))
    constructor
    · have value := remaining.1
      rw [show mid.mem = _ from part.1, show mid.reg 7#5 = _ from ptr, show mid.reg source = _ from src] at value
      exact value
    · rw [remaining.2, show mid.pc = _ from part.2, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add]
      congr 2
      simp only [List.length_cons]
      omega

private theorem run_le_split (s : CPU) (source : Reg) (off : Nat) :
    runDecoded (storeLeWord source off) s =
      runDecoded ((List.range' 1 7).flatMap (storeLeOctet source off))
        ((scalar (.store .byte source 7 (BitVec.ofNat 64 off)) 4).step s) := by
  simp only [storeLeWord, runDecoded, List.foldl_cons]

set_option maxRecDepth 11000 in
set_option maxHeartbeats 1800000 in
theorem store_le_value (s : CPU) (source : Reg) (off : Nat) (safe : source ≠ 0#5 ∧ source ≠ 31#5) :
    LittleEndianStore s (runDecoded (storeLeWord source off) s) source off := by
  let first := scalar (.store .byte source 7 (BitVec.ofNat 64 off)) 4
  let mid := first.step s
  have mem : mid.mem = s.mem.write8 (s.reg 7#5 + BitVec.ofNat 64 off) ((s.reg source).extractLsb' 0 8) := rfl
  have _src : mid.reg source = s.reg source := rfl
  have _ptr : mid.reg 7#5 = s.reg 7#5 := rfl
  have tail := store_le_tail mid source off (List.range' 1 7)
    (fun i hit => by rw [List.mem_range'] at hit; omega) safe.2
  rw [run_le_split]
  refine ⟨?_, ?_⟩
  · have next : mid.pc = s.pc + 4#64 := rfl
    have atPC := tail.2
    rw [next] at atPC
    exact atPC.trans (by simp [BitVec.add_assoc])
  · have bytes := tail.1
    rw [bytes, mem, _src, _ptr]
    simp only [show List.range' 1 7 = [1, 2, 3, 4, 5, 6, 7] by decide +kernel, List.foldl_cons, List.foldl_nil,
      Arm64.Memory.write64, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_zero]


theorem store_le_keep (s : CPU) (source : Reg) (off : Nat) (r : Reg) (safe : r ≠ 31#5) :
    (runDecoded (storeLeWord source off) s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op hit
  simp only [storeLeWord, List.mem_cons, List.mem_flatMap] at hit
  rcases hit with same | ⟨i, _, same⟩
  · subst op
    intro eq
    cases eq
  · simp only [storeLeOctet, List.mem_cons, List.not_mem_nil, or_false] at same
    rcases same with rfl | rfl
    · exact fun eq => safe (Option.some.inj eq).symm
    · intro eq
      cases eq

structure HeaderWritten (s out : CPU) : Prop where
  pc : out.pc = s.pc + 16#64
  status : out.reg 10#5 = 0#64
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = (s.mem.write64 (s.reg 21#5 + 8#64) 24).write64 (s.reg 21#5 + 16#64) (s.reg 22#5 + 16#64)

set_option maxRecDepth 11000 in
theorem write_header_effect (s : CPU) : HeaderWritten s (runDecoded writeHeader s) := by
  simp only [writeHeader, runDecoded, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.reg_zero, if_false, if_true,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc]

end Crypto.AES128GCMAE.RISCV64
