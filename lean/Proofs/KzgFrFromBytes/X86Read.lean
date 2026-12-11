import Proofs.KzgFrFromBytes.X86Code
import Proofs.KzgFrFromDigest.X86Entry

namespace Crypto.Kzg.FrFromBytes.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_effect literalMemory)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def loadOperand (source loadWidth : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem (fromReg .rdi (BitVec.ofNat 64 source))), loadWidth⟩

theorem load_effect (s : Cpu) (source loadWidth : Nat) (live : s.ms = none) :
    step (loadOperand source loadWidth) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 source))
      rip := s.rip + BitVec.ofNat 64 loadWidth} := by
  rw [loadOperand, step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.getReg, Value.writeView, Ea.addr, Ea.offset, fromReg]

def stagedWord (s : Cpu) (source target loadWidth storeWidth : Nat) : Cpu :=
  let v := FrFromDigest.decodeWord (byteView s.mem) (s.regs.get .rdi + BitVec.ofNat 64 source)
  { s with mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 target) v
           regs := s.regs.set .rax v
           rip := s.rip + BitVec.ofNat 64 (loadWidth + 3 + storeWidth) }

set_option maxRecDepth 16000 in
theorem word_effect (s : Cpu) (source target loadWidth storeWidth : Nat) (live : s.ms = none) :
    execute (decodeWord source target loadWidth storeWidth) s = stagedWord s source target loadWidth storeWidth := by
  change execute [loadOperand source loadWidth, ⟨.bswap .q .rax, 3⟩,
    saveWord .rsp (BitVec.ofNat 64 target) .rax storeWidth] s = _
  simp only [execute, List.foldl_cons, List.foldl_nil, load_effect _ _ _ live,
    reverse_effect, save_word_effect, live, Regs.get_set_same,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]

  simp only [stagedWord, live, ← reverse_load_word, byteView_read64, BitVec.ofNat_add, BitVec.add_assoc]
  congr 1

structure InputFrame (s : Cpu) : Prop where
  input : (⟨s.regs.get .rdi, 32⟩ : Region).Valid
  stack : (⟨s.regs.get .rsp, 32⟩ : Region).Valid
  apart : (⟨s.regs.get .rsp, 32⟩ : Region).Disjoint ⟨s.regs.get .rdi, 32⟩

private theorem subWindow (r : Region) (valid : r.Valid) (off width : Nat) (positive : 0 < width)
    (within : off + width ≤ r.bytes) :
    let cut : Region := ⟨r.base + BitVec.ofNat 64 off, width⟩
    cut.Valid ∧ ∀ p, cut.Contains p → r.Contains p := by
  have cap : r.base.toNat + r.bytes ≤ 2^64 := valid
  have bounded : off < 2^64 := by omega
  have address : r.base.toNat + off < 2^64 := by omega
  simp only [Region.Valid, Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bounded, Nat.mod_eq_of_lt address]
  exact ⟨by omega, fun p h => by omega⟩

theorem written_read {s : Cpu} (frame : InputFrame s) (m : Mem) (value : Val) (source target : Nat)
    (input : source + 8 ≤ 32) (output : target + 8 ≤ 32) :
    (byteView (m.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 target) value)).read64
      (s.regs.get .rdi + BitVec.ofNat 64 source) =
    (byteView m).read64 (s.regs.get .rdi + BitVec.ofNat 64 source) := by
  have cut := subWindow _ frame.stack target 8 (by decide) output
  rw [byteView_write64]
  apply read64_eq_of_cells
  intro i
  let p := s.regs.get .rdi + BitVec.ofNat 64 source + BitVec.ofNat 64 i.val
  have inInput : (⟨s.regs.get .rdi, 32⟩ : Region).Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ frame.input _ (by change source + i.val < 32; have := i.isLt; omega)
  have outside : ¬ (⟨s.regs.get .rsp + BitVec.ofNat 64 target, 8⟩ : Region).Contains p :=
    fun hit => frame.apart p ⟨cut.2 p hit, inInput⟩
  exact write64_cells_outside _ _ _ _ (caller_outside_delta _ cut.1 p outside)

theorem written_word {s : Cpu} (frame : InputFrame s) (m : Mem) (value : Val) (source target : Nat)
    (input : source + 8 ≤ 32) (output : target + 8 ≤ 32) :
    FrFromDigest.decodeWord (byteView (m.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 target) value))
      (s.regs.get .rdi + BitVec.ofNat 64 source) =
    FrFromDigest.decodeWord (byteView m) (s.regs.get .rdi + BitVec.ofNat 64 source) := by
  simp only [← reverse_load_word, written_read frame m value source target input output]

theorem staged_live (s : Cpu) (a b c d : Nat) : (stagedWord s a b c d).ms = s.ms := rfl

def afterWords (s : Cpu) : Cpu :=
  stagedWord (stagedWord (stagedWord (stagedWord s 24 0 4 4) 16 8 4 5) 8 16 4 5) 0 24 3 5

theorem words_stack (s : Cpu) : (afterWords s).regs.get .rsp = s.regs.get .rsp := by
  simp [afterWords, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]

theorem words_source (s : Cpu) : (afterWords s).regs.get .rdi = s.regs.get .rdi := by
  simp [afterWords, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi)]

theorem words_pc (s : Cpu) : (afterWords s).rip = s.rip + 46#64 := by
  simp only [afterWords, stagedWord, BitVec.add_assoc]
  rfl

theorem words_live (s : Cpu) : (afterWords s).ms = s.ms := by
  simp only [afterWords, staged_live]

theorem words_other (s : Cpu) : (afterWords s).regs.get .rdi = s.regs.get .rdi := by
  simp only [afterWords, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi)]

theorem words_memory (s : Cpu) (frame : InputFrame s) :
    (afterWords s).mem = literalMemory s.mem (s.regs.get .rsp) (digestWords (byteView s.mem) (s.regs.get .rdi)) := by
  simp only [afterWords, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi)]
  repeat' rw [written_word frame _ _ _ _ (by decide) (by decide)]
  simp only [literalMemory, digestWords, BitVec.add_zero]

end Crypto.Kzg.FrFromBytes.X86_64
