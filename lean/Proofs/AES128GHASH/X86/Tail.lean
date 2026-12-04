import Proofs.AES128GHASH.X86.Control
import Proofs.AES128GHASH.X86.RepReplay
import Proofs.HMACSHA256.ARM64Memory
import Proofs.X86_64.Memory64

open AES128GHASH.Image

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect immediate immediate_effect)
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copySteps_prefix copy_done_register copy_done)
open Crypto.X86_64 (byteView byteView_write64 byteView_read)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside)

def zeroWord (off : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := off}) (.imm 0), len⟩

def setupTail : List Instr :=
  [zeroWord 0 8, zeroWord 8 9, move .rsi .rdx, move .rdi .rsp]

def selectTail : List Instr := [move .rdx .rsp, immediate .rcx 16]

theorem tail_bytes :
    ((x86_64.filter fun (off, _) => 0x3a ≤ off && off < 0x51).map Prod.snd).mapM x86DecodeGhash = some setupTail ∧
    decodeAt 0x51 = some copyByte ∧
    ((x86_64.filter fun (off, _) => 0x53 ≤ off && off < 0x5b).map Prod.snd).mapM x86DecodeGhash = some selectTail :=
  by decide +kernel

theorem zero_effect (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none) :
    X86.step (zeroWord off len) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp + off) (0#64)
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [zeroWord, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Ea.addr, Ea.offset, Scale.toVal, Value.trunc_q, BitVec.add_comm]

structure TailSetup (s out : Cpu) : Prop where
  mem : out.mem = (s.mem.writeSize .q (s.regs.get .rsp) 0#64).writeSize .q (s.regs.get .rsp + 8#64) 0#64
  source : out.regs.get .rsi = s.regs.get .rdx
  dest : out.regs.get .rdi = s.regs.get .rsp
  pc : out.rip = s.rip + 23#64
  live : out.ms = none
  df : out.flags.df = s.flags.df
  regs : ∀ r, r ≠ .rsi → r ≠ .rdi → out.regs.get r = s.regs.get r

theorem setup_tail_effect (s : Cpu) (live : s.ms = none) : TailSetup s (execute setupTail s) := by
  simp only [setupTail, execute, List.foldl_cons, List.foldl_nil]
  rw [zero_effect _ 0 _ live, zero_effect _ 8 _ (by exact live),
    move_effect _ .rsi .rdx (by exact live), move_effect _ .rdi .rsp (by exact live)]
  refine ⟨?_, ?_, ?_, ?_, live, rfl, ?_⟩
  · change (s.mem.writeSize .q (s.regs.get .rsp + 0#64) 0#64).writeSize .q (s.regs.get .rsp + 8#64) 0#64 = _
    rw [BitVec.add_zero]
  · simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  · simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  · simp only [BitVec.add_assoc]
    rfl
  · intro r src dst
    rw [Regs.get_set_ne _ _ _ _ dst.symm, Regs.get_set_ne _ _ _ _ src.symm]

private theorem clear_words (s : Cpu) (live : s.ms = none) :
    byteView (execute setupTail s).mem = writeWords (byteView s.mem) (s.regs.get .rsp) (fun _ => 0#64) 2 := by
  rw [(setup_tail_effect s live).mem, byteView_write64, byteView_write64]
  simp only [writeWords, Nat.reduceMul, BitVec.add_zero]

theorem setup_tail_zero (s : Cpu) (live : s.ms = none) (i : Nat) (within : i < 16) :
    (execute setupTail s).mem.read (s.regs.get .rsp + BitVec.ofNat 64 i) = 0#8 := by
  let sub : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  have combined : 8 * (i / 8) + sub.val = i := by dsimp [sub]; omega
  rw [← byteView_read, clear_words s live]
  have stored := writeWords_byte (byteView s.mem) (s.regs.get .rsp) (fun _ => 0#64) 2
    (i / 8) sub (by omega) (by decide)
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, combined, BitVec.extractLsb'_zero] using stored

theorem setup_tail_frame (s : Cpu) (live : s.ms = none) (p : Val) (outside : 16 ≤ (p - s.regs.get .rsp).toNat) :
    (execute setupTail s).mem.read p = s.mem.read p := by
  rw [← byteView_read, clear_words s live, ← byteView_read s.mem p]
  exact Crypto.ARM64.Imported.read8_of_cell p (writeWords_outside _ _ _ 2 p outside)

structure TailSelect (s out : Cpu) : Prop where
  source : out.regs.get .rdx = s.regs.get .rsp
  count : out.regs.get .rcx = 16#64
  mem : out.mem = s.mem
  pc : out.rip = s.rip + 8#64
  live : out.ms = none
  df : out.flags.df = s.flags.df
  regs : ∀ r, r ≠ .rdx → r ≠ .rcx → out.regs.get r = s.regs.get r

theorem select_tail_effect (s : Cpu) (live : s.ms = none) : TailSelect s (execute selectTail s) := by
  simp only [selectTail, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdx .rsp live, immediate_effect _ .rcx 16 (by decide) (by exact live)]
  refine ⟨?_, ?_, rfl, ?_, live, rfl, ?_⟩
  · simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  · simp only [Regs.get_set_same]
    rfl
  · rw [BitVec.add_assoc]
    rfl
  · intro r src cnt
    rw [Regs.get_set_ne _ _ _ _ cnt.symm, Regs.get_set_ne _ _ _ _ src.symm]

def padTail (s : Cpu) (length : Nat) : Cpu :=
  execute selectTail (copySteps (execute setupTail s) (length + 1))

structure Padded (s out : Cpu) (length : Nat) : Prop where
  source : out.regs.get .rdx = s.regs.get .rsp
  count : out.regs.get .rcx = 16#64
  pc : out.rip = s.rip + 33#64
  live : out.ms = none
  df : out.flags.df = s.flags.df
  scratch : ∀ i < 16, out.mem.read (s.regs.get .rsp + BitVec.ofNat 64 i) =
    if i < length then s.mem.read (s.regs.get .rdx + BitVec.ofNat 64 i) else 0#8
  frame : ∀ p, 16 ≤ (p - s.regs.get .rsp).toNat → out.mem.read p = s.mem.read p
  regs : ∀ r, r ∉ [GPR.rdx, .rcx, .rsi, .rdi] → out.regs.get r = s.regs.get r

attribute [local irreducible] execute copySteps

set_option maxRecDepth 8192 in
theorem pad_tail_effect (s : Cpu) (live : s.ms = none) (df : s.flags.df = false)
    (length : Nat) (fits : length < 16) (size : s.regs.get .rcx = BitVec.ofNat 64 length)
    (apart : ∀ i < length, 16 ≤ (s.regs.get .rdx + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    Padded s (padTail s length) length := by
  let cleared := execute setupTail s
  let copied := copySteps cleared (length + 1)
  have initial : TailSetup s cleared := setup_tail_effect s live
  have emptyFlags : cleared.flags.df = false := initial.df.trans df
  have original : cleared.regs.get .rcx = BitVec.ofNat 64 length :=
    (initial.regs .rcx (by decide) (by decide)).trans size
  have separate : ∀ i < length, length ≤ (cleared.regs.get .rsi + BitVec.ofNat 64 i - cleared.regs.get .rdi).toNat := by
    intro i inside
    rw [initial.source, initial.dest]
    exact Nat.le_trans (by omega) (apart i inside)
  obtain ⟨pc, active, flags, bytes, frame⟩ :=
    copy_done cleared length initial.live emptyFlags original (by omega) separate
  have selection := select_tail_effect copied active
  have sameSP : copied.regs.get .rsp = s.regs.get .rsp :=
    (copy_done_register cleared length initial.live emptyFlags original (by omega) separate .rsp
      (by decide) (by decide) (by decide)).trans (initial.regs .rsp (by decide) (by decide))
  change Padded s (execute selectTail copied) length
  refine ⟨selection.source.trans sameSP, selection.count, ?_, selection.live, ?_, ?_, ?_, ?_⟩
  · rw [selection.pc, show copied.rip = _ from pc, initial.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · exact selection.df.trans ((congrArg Flags.df flags).trans initial.df)
  · intro i within
    rw [selection.mem]
    by_cases present : i < length
    · rw [if_pos present, ← initial.dest, bytes i present, initial.source]
      exact setup_tail_frame s live _ (apart i present)
    · rw [if_neg present, ← initial.dest, frame _ ?_, initial.dest]
      · exact setup_tail_zero s live i within
      · rw [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
  · intro p outside
    rw [selection.mem]
    have kept := frame p (by rw [initial.dest]; omega)
    exact kept.trans (setup_tail_frame s live p outside)
  · intro r excluded
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at excluded
    obtain ⟨src, cnt, si, di⟩ := excluded
    exact (selection.regs r src cnt).trans
      ((copy_done_register cleared length initial.live emptyFlags original (by omega) separate r si di cnt).trans
        (initial.regs r si di))

#print axioms pad_tail_effect
end AES128GHASH.X86_64
