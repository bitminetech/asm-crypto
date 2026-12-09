import Proofs.BlsFpFromBytes.X86ADXStandardCompare
import Proofs.BlsFpFromBytes.X86ADXStandardInput
import Proofs.KzgFrFromDigest.X86Entry
import Proofs.BlsFpCanonical.X86Prepared
import Proofs.BlsFpToBytes.Reversal

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFpCanonical.X86_64 (framed framed_reg framed_memory framed_pc framed_stack locals)
open Crypto.Kzg.FrFromDigest (reverse_load_word)
open Crypto.Poly1305.X86_64 (execute_append move)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

private theorem parent_frame (s : Cpu) (live : s.ms = none) : execute prologue s = framed s :=
  Crypto.BlsFpCanonical.X86_64.framed_effect s live

def literalMemory (m : Mem) (p : Val) (w : Words) : Mem :=
  let low := ((m.writeSize .q p w.w0).writeSize .q (p + 8#64) w.w1).writeSize .q (p + 16#64) w.w2
  ((low.writeSize .q (p + 24#64) w.w3).writeSize .q (p + 32#64) w.w4).writeSize .q (p + 40#64) w.w5

structure InputFrame (s : Cpu) : Prop where
  input : (⟨s.regs.get .rdi, 48⟩ : Region).Valid
  stack : (⟨s.regs.get .rsp, 48⟩ : Region).Valid
  apart : (⟨s.regs.get .rsp, 48⟩ : Region).Disjoint ⟨s.regs.get .rdi, 48⟩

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
    (input : source + 8 ≤ 48) (output : target + 8 ≤ 48) :
    (byteView (m.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 target) value)).read64
      (s.regs.get .rdi + BitVec.ofNat 64 source) =
    (byteView m).read64 (s.regs.get .rdi + BitVec.ofNat 64 source) := by
  have cut := subWindow _ frame.stack target 8 (by decide) output
  rw [byteView_write64]
  apply read64_eq_of_cells
  intro i
  let p := s.regs.get .rdi + BitVec.ofNat 64 source + BitVec.ofNat 64 i.val
  have inInput : (⟨s.regs.get .rdi, 48⟩ : Region).Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ frame.input _ (by change source + i.val < 48; have := i.isLt; omega)
  have outside : ¬ (⟨s.regs.get .rsp + BitVec.ofNat 64 target, 8⟩ : Region).Contains p :=
    fun hit => frame.apart p ⟨cut.2 p hit, inInput⟩
  exact write64_cells_outside _ _ _ _ (caller_outside_delta _ cut.1 p outside)

theorem written_word {s : Cpu} (frame : InputFrame s) (m : Mem) (value : Val) (source target : Nat)
    (input : source + 8 ≤ 48) (output : target + 8 ≤ 48) :
    Crypto.Kzg.FrFromDigest.decodeWord (byteView (m.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 target) value))
      (s.regs.get .rdi + BitVec.ofNat 64 source) =
    Crypto.Kzg.FrFromDigest.decodeWord (byteView m) (s.regs.get .rdi + BitVec.ofNat 64 source) := by
  simp only [← reverse_load_word, written_read frame m value source target input output]

def afterWords (s : Cpu) : Cpu :=
  let low := stagedWord (stagedWord (stagedWord s 40 0 4 4) 32 8 4 5) 24 16 4 5
  stagedWord (stagedWord (stagedWord low 16 24 4 5) 8 32 4 5) 0 40 3 5

theorem words_stack (s : Cpu) : (afterWords s).regs.get .rsp = s.regs.get .rsp := by
  simp [afterWords, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]

theorem words_pc (s : Cpu) : (afterWords s).rip = s.rip + 70#64 := by
  simp only [afterWords, stagedWord, BitVec.add_assoc]
  rfl

theorem words_live (s : Cpu) : (afterWords s).ms = s.ms := by
  simp only [afterWords, staged_live]

theorem words_memory (s : Cpu) (frame : InputFrame s) :
    (afterWords s).mem = literalMemory s.mem (s.regs.get .rsp) (reverseWords (readLimbs s.mem (s.regs.get .rdi))) := by
  simp only [afterWords, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi)]
  repeat' rw [written_word frame _ _ _ _ (by decide) (by decide)]
  simp only [literalMemory, reverseWords, readLimbs, ← reverse_load_word, byteView_read64,
    BitVec.ofNat_eq_ofNat, BitVec.add_zero]

def savedDestination (s : Cpu) : Cpu :=
  let u := framed s
  {u with regs := u.regs.set .rbx (s.regs.get .rsi), rip := u.rip + 3#64}

def loaded (s : Cpu) : Cpu := afterWords (savedDestination s)

theorem save_destination (s : Cpu) (live : s.ms = none) :
    step (move .rbx .rsi) (framed s) = savedDestination s := by
  have liveF : (framed s).ms = none := live
  have dst := framed_reg s .rsi (by decide)
  simp [move, step, Cpu.stopped, liveF, Op.lockIllegal, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem,
    savedDestination, dst]

set_option maxRecDepth 15000 in
theorem input_effect (s : Cpu) (live : s.ms = none) : execute loadPrefix s = loaded s := by
  have liveF : (savedDestination s).ms = none := live
  rw [loadPrefix, execute_append, execute_append, execute_append, execute_append, execute_append, execute_append, execute_append,
    parent_frame s live]
  change execute _ (execute _ (execute _ (execute _ (execute _ (execute _ (step (move .rbx .rsi) (framed s))))))) = _
  rw [save_destination s live]
  simp only [word_effect, stagedWord, liveF, loaded, afterWords]

theorem loaded_pc (s : Cpu) : (loaded s).rip = s.rip + 87#64 := by
  unfold loaded
  rw [words_pc]
  change (framed s).rip + 3#64 + 70#64 = _
  rw [framed_pc, BitVec.add_assoc, BitVec.add_assoc]; rfl

theorem loaded_stack (s : Cpu) : (loaded s).regs.get .rsp = locals s := by
  rw [loaded, words_stack, savedDestination, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp)]
  exact framed_stack s

theorem loaded_live (s : Cpu) (live : s.ms = none) : (loaded s).ms = none :=
  (words_live _).trans live

theorem loaded_output (s : Cpu) : (loaded s).regs.get .rbx = s.regs.get .rsi := by
  simp [loaded, afterWords, stagedWord, savedDestination, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbx)]

theorem loaded_memory (s : Cpu) (frame : InputFrame (savedDestination s)) :
    (loaded s).mem = literalMemory (pushedMemory s 6) (locals s)
      (reverseWords (readLimbs (pushedMemory s 6) (s.regs.get .rdi))) := by
  rw [loaded, words_memory _ frame]
  have source : (savedDestination s).regs.get .rdi = s.regs.get .rdi := by
    unfold savedDestination
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rdi)]
    exact framed_reg s .rdi (by decide)
  have stack : (savedDestination s).regs.get .rsp = locals s := (words_stack _).symm.trans (loaded_stack s)
  have memory : (savedDestination s).mem = pushedMemory s 6 := framed_memory s
  rw [source, stack, memory]

end Crypto.BlsFpFromBytes.StandardADXX86_64
