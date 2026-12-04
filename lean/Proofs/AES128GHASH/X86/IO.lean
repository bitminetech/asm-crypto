import Proofs.AES128GHASH.X86.Frame
import Proofs.AES128GHASH.X86.Block
import Proofs.ChaCha20.KernelBV

open AES128GHASH.Image

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect move move_effect)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (read64_write64)

def swapReg (r : GPR) : Instr := ⟨.bswap .q r, 3⟩

theorem swap_word (s : Cpu) (r : GPR) (live : s.ms = none) :
    X86.step (swapReg r) s = {s with regs := s.regs.set r (Value.bswap .q (s.regs.get r)), rip := s.rip + 3#64} := by
  simp [swapReg, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg]

def loadState : List Instr :=
  [move .rbp .rdi,
    loadWord .r8 .rdi 0 3, swapReg .r8, loadWord .r9 .rdi 8 4, swapReg .r9,
    loadWord .r10 .rsi 0 3, swapReg .r10, loadWord .r11 .rsi 8 4, swapReg .r11]

def storeState : List Instr :=
  [swapReg .r8, swapReg .r9,
    ⟨.mov .q (.mem (fromReg .rbp 0#64)) (.reg .r8), 4⟩, ⟨.mov .q (.mem (fromReg .rbp 8#64)) (.reg .r9), 4⟩]

theorem io_bytes :
    ((x86_64.filter fun (off, _) => 0xe ≤ off && off < 0x2b).map Prod.snd).mapM x86DecodeGhash = some loadState ∧
    ((x86_64.filter fun (off, _) => 0xd8 ≤ off && off < 0xe6).map Prod.snd).mapM x86DecodeGhash = some storeState :=
  by decide +kernel

structure LoadedState (s out : Cpu) : Prop where
  state : (values out.regs).input = limbsAt s.mem (s.regs.get .rdi)
  key : Limbs.mk (out.regs.get .r10) (out.regs.get .r11) = limbsAt s.mem (s.regs.get .rsi)
  remembered : out.regs.get .rbp = s.regs.get .rdi
  pc : out.rip = s.rip + 29#64
  memory : out.mem = s.mem
  live : out.ms = none
  direction : out.flags.df = s.flags.df
  kept : ∀ r, r ∉ [GPR.rbp, .r8, .r9, .r10, .r11] → out.regs.get r = s.regs.get r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem load_state_effect (s : Cpu) (live : s.ms = none) : LoadedState s (execute loadState s) := by
  simp only [loadState, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbp .rdi live,
    load_word_effect _ .r8 .rdi 0 3 (by exact live), swap_word _ .r8 (by exact live),
    load_word_effect _ .r9 .rdi 8 4 (by exact live), swap_word _ .r9 (by exact live),
    load_word_effect _ .r10 .rsi 0 3 (by exact live), swap_word _ .r10 (by exact live),
    load_word_effect _ .r11 .rsi 8 4 (by exact live), swap_word _ .r11 (by exact live)]
  refine ⟨?_, ?_, ?_, ?_, rfl, live, rfl, ?_⟩
  all_goals try (
    simp (config := {decide := true}) only [values, limbsAt, Regs.get_set_same, Regs.get_set_ne,
      BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat])
  · intro r safe
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at safe
    obtain ⟨bp, hi, lo, keyHi, keyLo⟩ := safe
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm bp), Regs.get_set_ne _ _ _ _ (Ne.symm hi),
      Regs.get_set_ne _ _ _ _ (Ne.symm lo), Regs.get_set_ne _ _ _ _ (Ne.symm keyHi), Regs.get_set_ne _ _ _ _ (Ne.symm keyLo)]

theorem store_word (s : Cpu) (source : GPR) (off : Val) (live : s.ms = none) :
    X86.step ⟨.mov .q (.mem (fromReg .rbp off)) (.reg source), 4⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rbp + off) (s.regs.get source)
              rip := s.rip + 4#64} := by
  rw [step_mov_mem_reg _ _ _ live rfl]
  simp [fromReg, Ea.addr, Ea.offset, Cpu.getReg, BitVec.add_comm]

private theorem reverse_twice (x : Val) : Value.bswap .q (Value.bswap .q x) = x := by
  simp only [reverseWord, Arm64.rev64]
  bv_kernel

structure StoredState (s out : Cpu) : Prop where
  memory : out.mem = (s.mem.writeSize .q (s.regs.get .rbp) (Value.bswap .q (s.regs.get .r8))).writeSize .q
    (s.regs.get .rbp + 8#64) (Value.bswap .q (s.regs.get .r9))
  words : limbsAt out.mem (s.regs.get .rbp) = (values s.regs).input
  pc : out.rip = s.rip + 14#64
  live : out.ms = none
  direction : out.flags.df = s.flags.df
  kept : ∀ r, r ≠ .r8 → r ≠ .r9 → out.regs.get r = s.regs.get r

set_option maxRecDepth 8192 in
theorem store_state_effect (s : Cpu) (live : s.ms = none) : StoredState s (execute storeState s) := by
  have stores :
      let out := execute storeState s
      out.mem = (s.mem.writeSize .q (s.regs.get .rbp) (Value.bswap .q (s.regs.get .r8))).writeSize .q
        (s.regs.get .rbp + 8#64) (Value.bswap .q (s.regs.get .r9)) ∧
      out.rip = s.rip + 14#64 ∧ out.ms = none ∧ out.flags.df = s.flags.df ∧
      ∀ r, r ≠ .r8 → r ≠ .r9 → out.regs.get r = s.regs.get r := by
    simp only [storeState, execute, List.foldl_cons, List.foldl_nil]
    rw [swap_word _ .r8 live, swap_word _ .r9 (by exact live), store_word _ .r8 0#64 (by exact live),
      store_word _ .r9 8#64 (by exact live)]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne,
      BitVec.add_assoc, BitVec.reduceAdd, live, eq_self, true_and]
    refine ⟨?_, ?_⟩
    · change (s.mem.writeSize .q (s.regs.get .rbp + 0#64) _).writeSize .q _ _ = _
      rw [BitVec.add_zero]
    · intro r notHi notLo
      rw [Regs.get_set_ne _ _ _ _ notLo.symm, Regs.get_set_ne _ _ _ _ notHi.symm]
  obtain ⟨memory, pc, active, dir, registers⟩ := stores
  refine ⟨memory, ?_, pc, active, dir, registers⟩
  rw [memory]
  unfold limbsAt values
  rw [read64_write64, reverse_twice]
  have beforeLower (j : Nat) (fit : j < 8) :
      8 ≤ (s.regs.get .rbp + BitVec.ofNat 64 j - (s.regs.get .rbp + 8#64)).toNat := by
    rw [← BitVec.sub_sub, Crypto.ARM64.Imported.address_delta, BitVec.toNat_sub, BitVec.toNat_ofNat]
    change 8 ≤ (2 ^ 64 - 8 + j % 2 ^ 64) % 2 ^ 64
    omega
  have unchanged := Mem.readN_congr
    ((s.mem.writeSize .q (s.regs.get .rbp) (Value.bswap .q (s.regs.get .r8))).writeSize .q
      (s.regs.get .rbp + 8#64) (Value.bswap .q (s.regs.get .r9)))
    (s.mem.writeSize .q (s.regs.get .rbp) (Value.bswap .q (s.regs.get .r8))) (s.regs.get .rbp) 8
    (fun j within => store64_outside _ _ _ _ (beforeLower j within))
  have unchanged64 :
      ((s.mem.writeSize .q (s.regs.get .rbp) (Value.bswap .q (s.regs.get .r8))).writeSize .q
        (s.regs.get .rbp + 8#64) (Value.bswap .q (s.regs.get .r9))).readSize .q (s.regs.get .rbp) =
      (s.mem.writeSize .q (s.regs.get .rbp) (Value.bswap .q (s.regs.get .r8))).readSize .q (s.regs.get .rbp) := unchanged
  rw [unchanged64, read64_write64, reverse_twice]

#print axioms load_state_effect
#print axioms store_state_effect
end AES128GHASH.X86_64
