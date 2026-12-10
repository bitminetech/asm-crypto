import Proofs.BlsG1Uncompress.X86HeaderBranches
import Proofs.BlsG1Uncompress.ARMInfinityBytes
import Proofs.X86_64.Memory64

namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

private def firstBytes : List Instr :=
  [⟨.movx .zero .d .b .rax (.mem (fromReg .rbx 1)), 4⟩,
   ⟨.movx .zero .d .w .rcx (.mem (fromReg .rbx 2)), 4⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩,
   ⟨.mov .d (.reg .rcx) (.mem (fromReg .rbx 4)), 3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩]

private def foldWord (offset : Nat) : Instr :=
  ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rbx (BitVec.ofNat 64 offset))), 4⟩

def tailScan : List Instr := firstBytes ++ [8, 16, 24, 32, 40].map foldWord

theorem tail_scan_code : (code.drop 16).take 10 = tailScan := by decide +kernel

theorem zero_extend_low_mask {n k : Nat} (word : BitVec n) (fits : n ≤ k) (width : k ≤ 64) :
    word.zeroExtend 64 &&& (BitVec.ofNat 64 (2 ^ k - 1)) = word.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (word.setWidth 64 &&& _).toNat = (word.setWidth 64).toNat
  rw [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (fits.trans width), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 64 from by
      have pow : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) width
      have pos : 0 < 2 ^ k := Nat.two_pow_pos _
      omega), Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (word.isLt.trans_le (Nat.pow_le_pow_right (by decide) fits))

private theorem read_byte (m : Mem) (p : Val) :
    m.readSize .b p = ((byteView m).read8 p).zeroExtend 64 := by
  simp [Mem.readSize, Size.bytes, Mem.readN, BitVec.zeroExtend]

private theorem read_half (m : Mem) (p : Val) :
    m.readSize .w p = ((byteView m).read16 p).zeroExtend 64 := by
  have combine (a b : BitVec 8) :
      b.setWidth 64 <<< 8 ||| a.setWidth 64 = (b ++ a).zeroExtend 64 :=
    (BitVec.setWidth_append_eq_shiftLeft_setWidth_or (b := b) (b' := a) (w'' := 64)).symm
  simpa [Mem.readSize, Size.bytes, Mem.readN, Arm64.Memory.read16, BitVec.add_assoc]
    using combine (m.read p) (m.read (p + 1))

private theorem read_word (m : Mem) (p : Val) :
    m.readSize .d p = ((byteView m).read32 p).zeroExtend 64 := by
  have combine (a b c d : BitVec 8) :
      ((d.setWidth 64 <<< 8 ||| c.setWidth 64) <<< 8 ||| b.setWidth 64) <<< 8 |||
        a.setWidth 64 = (d ++ c ++ b ++ a).zeroExtend 64 := by
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  simpa [Mem.readSize, Size.bytes, Mem.readN, Arm64.Memory.read32, BitVec.add_assoc]
    using combine (m.read p) (m.read (p + 1)) (m.read (p + 2)) (m.read (p + 3))

private theorem or_reg_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩ s =
      let v := s.regs.get .rax ||| s.regs.get .rcx
      { s with
        regs := s.regs.set .rax v
        flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 3#64 } := by
  rw [step_or_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]

private theorem load_word_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.mem (fromReg .rbx 4)), 3⟩ s =
      { s with
        regs := s.regs.set .rcx (((byteView s.mem).read32 (s.regs.get .rbx + 4)).zeroExtend 64)
        rip := s.rip + 3#64 } := by
  rw [step_mov_reg_mem .d .rcx _ live rfl]
  simp [Ea.addr, Ea.offset, fromReg, read_word, Value.writeView, Value.trunc, Size.mask]
  have mask (word : BitVec 32) : word.setWidth 64 &&& 4294967295#64 = word.setWidth 64 :=
    zero_extend_low_mask (k := 32) word (by decide) (by decide)
  rw [mask]

private theorem or_mem_effect (s : Cpu) (offset : Nat) (live : s.ms = none) :
    step (foldWord offset) s =
      let v := s.regs.get .rax ||| s.mem.readSize .q (s.regs.get .rbx + BitVec.ofNat 64 offset)
      { s with
        regs := s.regs.set .rax v
        flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 4#64 } := by
  rw [foldWord, step_or_reg_op .q .rax false _ live rfl]
  simp [Cpu.getReg, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, fromReg, Value.trunc_q,
    Value.writeView_q, BitVec.add_comm]

structure Scanned (s t : Cpu) : Prop where
  value : t.regs.get .rax = Crypto.BlsG1Uncompress.ARM64.tailValue (byteView s.mem) (s.regs.get .rbx)
  pc : t.rip = s.rip + 37#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  memory : t.mem = s.mem
  live : t.ms = none

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem scan_tail (s : Cpu) (live : s.ms = none) : Scanned s (execute tailScan s) := by
  simp (config := {decide := true}) only [tailScan, firstBytes, execute,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  rw [step_movx_memsrc .zero .d .b .rax _ live rfl]
  rw [step_movx_memsrc .zero .d .w .rcx _ (by exact live) rfl]
  simp (disch := exact live) only [or_reg_effect, load_word_effect, or_mem_effect]
  constructor <;> simp (config := {decide := true}) [Cpu.getReg, Cpu.readOperand, Cpu.readMem, Cpu.setReg,
    Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Ea.addr, Ea.offset, fromReg, Value.writeView_q, Value.trunc_q,
    Value.writeView, Value.trunc, Value.zext, Size.mask, Oracle.draw,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]
  simp only [read_byte, read_half, read_word, byteView_read64]
  rw [Crypto.BlsG1Uncompress.ARM64.tailValue]
  have mask8 (byte : BitVec 8) :
      byte.zeroExtend 64 &&& 255#64 &&& 4294967295#64 = byte.zeroExtend 64 := by
    rw [show byte.zeroExtend 64 &&& 255#64 = byte.zeroExtend 64 from zero_extend_low_mask (k := 8) byte (by decide) (by decide)]
    exact zero_extend_low_mask (k := 32) byte (by decide) (by decide)
  have mask16 (half : BitVec 16) :
      half.zeroExtend 64 &&& 65535#64 &&& 4294967295#64 = half.zeroExtend 64 := by
    rw [show half.zeroExtend 64 &&& 65535#64 = half.zeroExtend 64 from zero_extend_low_mask (k := 16) half (by decide) (by decide)]
    exact zero_extend_low_mask (k := 32) half (by decide) (by decide)
  rw [mask8, mask16]
  simp only [BitVec.zeroExtend_eq_setWidth]
  have fold (a b c d e f g h : Val) :
      a ||| b ||| c ||| d ||| e ||| f ||| g ||| h =
        a ||| d ||| e ||| f ||| g ||| h ||| b ||| c := by ac_rfl
  exact fold _ _ _ _ _ _ _ _

theorem scanned_infinity_bytes (s : Cpu) (live : s.ms = none) :
    (execute tailScan s).regs.get .rax = 0#64 ↔
      EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
        (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (byteView s.mem) (s.regs.get .rbx))) 1 = true :=
  (scan_tail s live).value ▸ Crypto.BlsG1Uncompress.ARM64.tail_value_eq _ _

end Crypto.BlsG1Uncompress.X86_64
