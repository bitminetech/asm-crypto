import Proofs.KzgFrFromDigest.X86Code
import Proofs.KzgFrFromDigest.Encoding
import Proofs.KzgFrMul.X86Call
import Proofs.Poly1305.X86MacFragments
import Proofs.ChaCha20.KernelBV

namespace Crypto.Kzg.FrFromDigest.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (lea_stack)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect)
open Crypto.X86_64 (byteView byteView_read64)

theorem reverse_word (v : Val) : Value.bswap .q v = Arm64.rev64 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.bswap, Value.byteRev, Value.trunc_q, Size.bytes, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Arm64.rev64]
  interval_cases i <;> simp (config := {decide := true})
  all_goals
    simp only [← BitVec.getLsbD_eq_getElem]
    repeat' first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb']
    simp (config := {decide := true})

theorem reverse_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bswap .q .rax, 3⟩ s = {s with
      regs := s.regs.set .rax (Arm64.rev64 (s.regs.get .rax))
      rip := s.rip + 3#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, reverse_word]

def loadOperand (source loadWidth : Nat) (sourceReg : GPR := .rsi) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem (fromReg sourceReg (BitVec.ofNat 64 source))), loadWidth⟩

theorem load_effect (s : Cpu) (source loadWidth : Nat) (live : s.ms = none)
    (sourceReg : GPR := .rsi) :
    step (loadOperand source loadWidth sourceReg) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get sourceReg + BitVec.ofNat 64 source))
      rip := s.rip + BitVec.ofNat 64 loadWidth} := by
  rw [loadOperand, step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.getReg, Value.writeView, Ea.addr, Ea.offset, fromReg]

def stagedWord (s : Cpu) (source target loadWidth storeWidth : Nat) (sourceReg : GPR := .rsi) : Cpu :=
  let v := FrFromDigest.decodeWord (byteView s.mem) (s.regs.get sourceReg + BitVec.ofNat 64 source)
  { s with mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 target) v
           regs := s.regs.set .rax v
           rip := s.rip + BitVec.ofNat 64 (loadWidth + 3 + storeWidth) }

set_option maxRecDepth 16000 in
theorem word_effect (s : Cpu) (source target loadWidth storeWidth : Nat)
    (live : s.ms = none) (sourceReg : GPR := .rsi) :
    execute (decodeWord source target loadWidth storeWidth sourceReg) s = stagedWord s source target loadWidth storeWidth sourceReg := by
  change execute [loadOperand source loadWidth sourceReg, ⟨.bswap .q .rax, 3⟩,
    saveWord .rsp (BitVec.ofNat 64 target) .rax storeWidth] s = _
  simp only [execute, List.foldl_cons, List.foldl_nil, load_effect _ _ _ live sourceReg,
    reverse_effect, save_word_effect, live, Regs.get_set_same,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]

  simp only [stagedWord, live, ← reverse_load_word, byteView_read64, BitVec.ofNat_add, BitVec.add_assoc]
  congr 1

def poolAddress : Instr :=
  ⟨.lea .q .rsi { ripRel := true, disp := BitVec.ofNat 64 (x86R2Offset - x86CallOffset) }, 7⟩

theorem destination_effect (s : Cpu) (live : s.ms = none) : X86.step moveDestination s = {
    s with regs := s.regs.set .rdx (s.regs.get .rsi), rip := s.rip + 3#64 } := by
  simp [moveDestination, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem]

theorem locate_pool (s : Cpu) (live : s.ms = none) :
    step poolAddress s = { s with
      regs := s.regs.set .rsi (s.rip + BitVec.ofNat 64 (7 + (x86R2Offset - x86CallOffset)))
      rip := s.rip + 7#64 } := by
  simp [poolAddress, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]
  rfl


open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView_write64)
open Crypto.P256.ModAdd (Words)

def literalMemory (m : Mem) (p : Val) (w : Words) : Mem :=
  (((m.writeSize .q p w.low).writeSize .q (p + 8#64) w.midLow).writeSize .q
    (p + 16#64) w.midHigh).writeSize .q (p + 24#64) w.high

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

theorem staged_live (s : Cpu) (a b c d : Nat) (sourceReg : GPR := .rsi) :
    (stagedWord s a b c d sourceReg).ms = s.ms := rfl

def afterWords (s : Cpu) : Cpu :=
  stagedWord (stagedWord (stagedWord (stagedWord s 24 0 4 4 .rdi) 16 8 4 5 .rdi) 8 16 4 5 .rdi) 0 24 3 5 .rdi

theorem materialize (s : Cpu) (live : s.ms = none) :
    execute prepareOperands s =
    execute [moveDestination, ⟨.lea .q .rdi (fromReg .rsp), 4⟩, poolAddress] (afterWords s) := by
  rw [prepareOperands]
  simp only [Crypto.Poly1305.X86_64.execute_append, word_effect, live, stagedWord, afterWords]
  rfl

theorem words_stack (s : Cpu) : (afterWords s).regs.get .rsp = s.regs.get .rsp := by
  simp [afterWords, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]

theorem words_source (s : Cpu) : (afterWords s).regs.get .rdi = s.regs.get .rdi := by
  simp [afterWords, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi)]

theorem words_pc (s : Cpu) : (afterWords s).rip = s.rip + 46#64 := by
  simp only [afterWords, stagedWord, BitVec.add_assoc]
  rfl

theorem words_live (s : Cpu) : (afterWords s).ms = s.ms := by
  simp only [afterWords, staged_live]

theorem words_dst (s : Cpu) : (afterWords s).regs.get .rsi = s.regs.get .rsi := by
  simp only [afterWords, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsi)]

theorem words_memory (s : Cpu) (frame : InputFrame s) :
    (afterWords s).mem = literalMemory s.mem (s.regs.get .rsp) (digestWords (byteView s.mem) (s.regs.get .rdi)) := by
  simp only [afterWords, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi)]
  repeat' rw [written_word frame _ _ _ _ (by decide) (by decide)]
  simp only [literalMemory, digestWords, BitVec.add_zero]

structure LiteralReady (s t : Cpu) : Prop where
  mem : t.mem = (afterWords s).mem
  ptr : t.regs.get .rsi = s.rip + BitVec.ofNat 64 (x86R2Offset - 14)
  stack : t.regs.get .rsp = s.regs.get .rsp
  dst : t.regs.get .rdx = s.regs.get .rsi
  src : t.regs.get .rdi = s.regs.get .rsp
  pc : t.rip = s.rip + 60#64
  live : t.ms = none

attribute [local irreducible] afterWords

set_option maxRecDepth 9000 in
set_option maxHeartbeats 900000 in
theorem literal_effect (s : Cpu) (live : s.ms = none) : LiteralReady s (execute prepareOperands s) := by
  rw [materialize s live]
  have active : (afterWords s).ms = none := (words_live s).trans live
  have lea : ⟨.lea .q .rdi (fromReg .rsp), 4⟩ = (⟨.lea .q .rdi {base := some .rsp, disp := 0#64}, 4⟩ : Instr) := rfl
  rw [lea]
  constructor <;>
    simp (config := {decide := true}) [execute, destination_effect, lea_stack, locate_pool, active, words_pc, words_stack,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, x86R2Offset, x86CallOffset, words_dst]

end Crypto.Kzg.FrFromDigest.X86_64
