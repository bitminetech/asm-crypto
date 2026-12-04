import Proofs.AES128GHASH.RISCV64.Inner

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg Memory Addr)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def appendByteCode (d base temp : Reg) (off : Addr) : List Op :=
  [scalar (.slli d d 8) 2, scalar (.load .byte temp base off) 4, scalar (.or d d temp) 4]

def loadStart (d base : Reg) (off : Addr) : List Op :=
  [scalar (.load .byte d base off) 4]

def loadSuffix (d base temp : Reg) (off : Addr) : Nat → List Op
  | 0 => []
  | n + 1 => loadSuffix d base temp off n ++ appendByteCode d base temp (off + BitVec.ofNat 64 (n + 1))

def loadBE (d base temp : Reg) (off : Addr) : List Op :=
  loadStart d base off ++ loadSuffix d base temp off 7

def loadByte (m : Memory) (p : Addr) : Addr := (m.read8 p).zeroExtend 64

def readBE (m : Memory) (p : Addr) : Nat → Addr
  | 0 => loadByte m p
  | n + 1 => (readBE m p n <<< 8) ||| loadByte m (p + BitVec.ofNat 64 (n + 1))

theorem all_loads_decode :
    ((riscv64.filter fun (off, _) => 0x6 ≤ off && off < 0x50).map Prod.snd).mapM decodeChunk =
      some (loadBE 14 10 31 0) ∧
    ((riscv64.filter fun (off, _) => 0x50 ≤ off && off < 0x9a).map Prod.snd).mapM decodeChunk =
      some (loadBE 15 10 31 8) ∧
    ((riscv64.filter fun (off, _) => 0x9a ≤ off && off < 0xe4).map Prod.snd).mapM decodeChunk =
      some (loadBE 16 11 31 0) ∧
    ((riscv64.filter fun (off, _) => 0xe4 ≤ off && off < 0x12e).map Prod.snd).mapM decodeChunk =
      some (loadBE 17 11 31 8) ∧
    ((riscv64.filter fun (off, _) => 0x15c ≤ off && off < 0x1a6).map Prod.snd).mapM decodeChunk =
      some (loadBE 5 12 31 0) ∧
    ((riscv64.filter fun (off, _) => 0x1aa ≤ off && off < 0x1f4).map Prod.snd).mapM decodeChunk =
      some (loadBE 5 12 31 8) := by
  decide +kernel

structure LoadRegs (d base temp : Reg) : Prop where
  dstNonzero : d ≠ 0#5
  tempNonzero : temp ≠ 0#5
  baseDst : base ≠ d
  baseTemp : base ≠ temp
  dstTemp : d ≠ temp

private theorem run_append (s : CPU) (xs ys : List Op) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  simp [runDecoded, List.foldl_append]

set_option linter.unusedSimpArgs false in
private theorem load_start_effect (s : CPU) (d base : Reg) (off : Addr)
    (dstNonzero : d ≠ 0#5) (baseDst : base ≠ d) :
    let out := runDecoded (loadStart d base off) s
    out.reg d = loadByte s.mem (s.reg base + off) ∧ out.reg base = s.reg base ∧
    out.mem = s.mem ∧ out.pc = s.pc + 4#64 := by
  by_cases baseZero : base = 0#5 <;>
    simp [loadStart, scalar, runDecoded, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, loadByte, dstNonzero, baseDst, baseZero, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

set_option linter.unusedSimpArgs false in
private theorem append_byte_effect (s : CPU) (d base temp : Reg) (off : Addr) (layout : LoadRegs d base temp) :
    let out := runDecoded (appendByteCode d base temp off) s
    out.reg d = (s.reg d <<< 8) ||| loadByte s.mem (s.reg base + off) ∧ out.reg base = s.reg base ∧
    out.mem = s.mem ∧ out.pc = s.pc + 10#64 := by
  by_cases baseZero : base = 0#5 <;>
    simp [appendByteCode, scalar, runDecoded, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, loadByte, layout.dstNonzero,
      layout.tempNonzero, layout.baseDst, layout.baseTemp, layout.dstTemp, Ne.symm layout.dstTemp,
      baseZero, BitVec.add_assoc, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

theorem read_be_effect (s : CPU) (d base temp : Reg) (off : Addr) (layout : LoadRegs d base temp)
    (n : Nat) :
    let out := runDecoded (loadStart d base off ++ loadSuffix d base temp off n) s
    out.reg d = readBE s.mem (s.reg base + off) n ∧ out.reg base = s.reg base ∧
    out.mem = s.mem ∧ out.pc = s.pc + BitVec.ofNat 64 (4 + 10 * n) := by
  induction n with
  | zero => exact load_start_effect s d base off layout.dstNonzero layout.baseDst
  | succ n ih =>
    let middle := runDecoded (loadStart d base off ++ loadSuffix d base temp off n) s
    have code : loadStart d base off ++ loadSuffix d base temp off (n + 1) =
        (loadStart d base off ++ loadSuffix d base temp off n) ++
          appendByteCode d base temp (off + BitVec.ofNat 64 (n + 1)) := by
      rw [loadSuffix, List.append_assoc]
    rw [code, run_append]
    obtain ⟨word, ptr, mem, pc⟩ := ih
    obtain ⟨word', ptr', mem', pc'⟩ := append_byte_effect middle d base temp
      (off + BitVec.ofNat 64 (n + 1)) layout
    have beforeDst : middle.reg d = readBE s.mem (s.reg base + off) n := word
    have beforePtr : middle.reg base = s.reg base := ptr
    have beforeMem : middle.mem = s.mem := mem
    have beforePC : middle.pc = s.pc + BitVec.ofNat 64 (4 + 10 * n) := pc
    refine ⟨?_, ptr'.trans ptr, mem'.trans mem, ?_⟩
    · rw [word', beforeDst, beforePtr, beforeMem, ← BitVec.add_assoc]
      rfl
    · rw [pc', beforePC, BitVec.add_assoc, ← show BitVec.ofNat 64 10 = 10#64 from rfl, ← BitVec.ofNat_add]
      congr 2

#print axioms all_loads_decode
#print axioms read_be_effect
end AES128GHASH.RV64
