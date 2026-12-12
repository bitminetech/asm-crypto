import Proofs.Ed25519Hash.X86Wrapper
import Proofs.X86_64.Memory64
import Proofs.Ed25519Hash.PrefixMemory

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

def copyPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => run copyBody (copyPrefix s n)

def prefixSource (s : Cpu) := s.regs.get .rdi
def prefixDestination (s : Cpu) := s.regs.get .rsp + 232#64
def inputWord (s : Cpu) (i : Nat) := s.mem.readSize .q (prefixSource s + BitVec.ofNat 64 (8 * i))

structure PrefixPlacement (s : Cpu) (words : Nat) : Prop where
  length : words = 4 ∨ words = 8
  live : s.ms = none
  canonicalPC : canonical s.rip = true
  index : s.regs.get .rcx = 0#64
  count : s.regs.get .rdx = BitVec.ofNat 64 (8 * words)
  sourceValid : (⟨prefixSource s, 8 * words⟩ : Region).Valid
  destinationValid : (⟨prefixDestination s, 8 * words⟩ : Region).Valid
  disjoint : (⟨prefixDestination s, 8 * words⟩ : Region).Disjoint ⟨prefixSource s, 8 * words⟩

structure PrefixView (s out : Cpu) (count words : Nat) : Prop where
  memory : byteView out.mem = writeWords (byteView s.mem) (prefixDestination s) (inputWord s) count
  indexReg : out.regs.get .rcx = BitVec.ofNat 64 (8 * count)
  lengthReg : out.regs.get .rdx = s.regs.get .rdx
  sourceReg : out.regs.get .rdi = s.regs.get .rdi
  stackReg : out.regs.get .rsp = s.regs.get .rsp
  messageReg : out.regs.get .rbp = s.regs.get .rbp
  outputReg : out.regs.get .rbx = s.regs.get .rbx
  live : out.ms = none
  pc : out.rip = if count < words then s.rip else s.rip + 19#64

theorem prefix_effect (s : Cpu) (words : Nat) (ready : PrefixPlacement s words)
    (n : Nat) (limit : n ≤ words) : PrefixView s (copyPrefix s n) n words := by
  have wordsPos : 0 < words := by rcases ready.length with rfl | rfl <;> decide
  have wordsFit : 8 * words < 2^32 := by rcases ready.length with rfl | rfl <;> decide
  induction n with
  | zero =>
    exact ⟨rfl, ready.index, rfl, rfl, rfl, rfl, rfl, ready.live, by simp [copyPrefix, wordsPos]⟩
  | succ n ih =>
    let mid := copyPrefix s n
    have prev := ih (by omega)
    have canonical : canonical mid.rip = true := by
      rw [prev.pc, if_pos (by omega : n < words)]
      exact ready.canonicalPC
    have step := copyWord_effect mid (8 * n) (8 * words) prev.live prev.indexReg
      (prev.lengthReg.trans ready.count) (by omega) wordsFit canonical
    have increment : 8 * n + 8 = 8 * (n + 1) := by omega
    have loaded : mid.mem.readSize .q (mid.regs.get .rdi + mid.regs.get .rcx) = inputWord s n := by
      rw [prev.sourceReg, prev.indexReg, inputWord, byteView_read64, prev.memory,
        byteView_read64, prefixSource]
      exact copy_preserves_input_word _ _ _ _ words n (by omega) ready.sourceValid
        ready.destinationValid ready.disjoint
    have stored : mid.regs.get .rsp + mid.regs.get .rcx + 232#64 =
        prefixDestination s + BitVec.ofNat 64 (8 * n) := by
      rw [prev.stackReg, prev.indexReg, prefixDestination]
      ac_rfl
    change PrefixView s (run copyBody mid) (n + 1) words
    refine ⟨?_, increment ▸ step.indexReg, step.lengthReg.trans prev.lengthReg,
      step.prefixReg.trans prev.sourceReg, step.stackReg.trans prev.stackReg,
      step.messageReg.trans prev.messageReg, step.outputReg.trans prev.outputReg, step.live, ?_⟩
    · rw [step.mem, copiedWordMemory, stored, loaded, byteView_write64, prev.memory]
      rfl
    · rw [step.pc, prev.pc, if_pos (by omega : n < words), increment]
      by_cases h : n + 1 < words
      · rw [if_pos h, if_pos (by omega : 8 * (n + 1) < 8 * words)]
      · rw [if_neg h, if_neg (by omega : ¬ 8 * (n + 1) < 8 * words)]

theorem copied_prefix_word (s : Cpu) (words : Nat) (ready : PrefixPlacement s words) (i : Fin words) :
    (copyPrefix s words).mem.readSize .q (prefixDestination s + BitVec.ofNat 64 (8 * i.val)) =
      inputWord s i.val := by
  have fit : 8 * words < 2^64 := by rcases ready.length with rfl | rfl <;> decide
  rw [byteView_read64, (prefix_effect s words ready words (by rfl)).memory]
  exact writeWords_word _ _ _ words i.val i.isLt fit

end Crypto.Ed25519.Hash.X86_64
