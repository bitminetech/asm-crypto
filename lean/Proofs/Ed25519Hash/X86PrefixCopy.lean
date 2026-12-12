import Proofs.Ed25519Hash.X86Wrapper
import Proofs.X86_64.Memory64
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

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

private theorem source_not_written {s : Cpu} {words n : Nat}
    (ready : PrefixPlacement s words) (fit : n < words) :
    (writeWords (byteView s.mem) (prefixDestination s) (inputWord s) n).read64
      (prefixSource s + BitVec.ofNat 64 (8 * n)) = (byteView s.mem).read64
      (prefixSource s + BitVec.ofNat 64 (8 * n)) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  let a := prefixSource s + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j.val
  have source : (⟨prefixSource s, 8 * words⟩ : Region).Contains a := by
    unfold a
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ ready.sourceValid _ (by change 8 * n + j.val < 8 * words; have := j.isLt; omega)
  have away := caller_outside_delta _ ready.destinationValid a
    (fun hit => ready.disjoint a ⟨hit, source⟩)
  exact (Nat.mul_le_mul_left 8 (Nat.le_of_lt fit)).trans away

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
      exact source_not_written ready (by omega)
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
