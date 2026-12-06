import Proofs.SHA512Block.X86IndexLatch
import Proofs.SHA512Block.RISCV64ScheduleReference
import Proofs.SHA512Block.Endian

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.SHA512Block (wellOrderedBytes reverse_read64_be)
open Crypto.SHA512Block.RISCV64 (StoredSchedule wordOffset)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Block)

def initialWords (s : Cpu) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofBE
    (wellOrderedBytes (byteView s.mem) (s.regs.get .rsi + wordOffset i)))

def initialBlock (s : Cpu) : Block := Vector.ofFn (fun i => initialWords s i.val)

def unpackRun (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => run unpackWordLatch (run unpackWord (unpackRun s n))

structure UnpackInput (s : Cpu) : Prop where
  ready : s.ms = none
  index : s.regs.get .rbp = 0#64
  canonicalEntry : canonical s.rip = true
  separate : ∀ i : Fin 16, ∀ j : Fin 8,
    128 ≤ (s.regs.get .rsi + wordOffset i.val + BitVec.ofNat 64 j.val - s.regs.get .rsp).toNat

structure UnpackRunView (s out : Cpu) (n : Nat) : Prop where
  memory : byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsp) (initialWords s) n
  index : out.regs.get .rbp = BitVec.ofNat 64 n
  stack : out.regs.get .rsp = s.regs.get .rsp
  source : out.regs.get .rsi = s.regs.get .rsi
  hash : out.regs.get .rdi = s.regs.get .rdi
  ready : out.ms = none
  pc : out.rip = s.rip + (if n = 16 then 20#64 else 0#64)

theorem indexed_read (s : Cpu) :
    readAddress s = s.regs.get .rsi + s.regs.get .rbp * 8#64 := by
  change (Ea.addr {base := some .rsi, index := some .rbp, scale := .s8} s s.rip) = _
  simp [Ea.addr, Ea.offset, Scale.toVal, BitVec.mul_comm,
    BitVec.add_comm]

theorem indexed_write (s : Cpu) :
    writeAddress s = s.regs.get .rsp + s.regs.get .rbp * 8#64 := by
  change (Ea.addr {base := some .rsp, index := some .rbp, scale := .s8} s s.rip) = _
  simp [Ea.addr, Ea.offset, Scale.toVal, BitVec.mul_comm,
    BitVec.add_comm]

private theorem index_word (n : Nat) : BitVec.ofNat 64 n * 8#64 = wordOffset n := by
  rw [wordOffset, Nat.mul_comm 8 n, BitVec.ofNat_mul]

private theorem inputWord_unmodified (s : Cpu) (ready : UnpackInput s) (n : Nat) (fit : n < 16) :
    (writeWords (byteView s.mem) (s.regs.get .rsp) (initialWords s) n).read64
        (s.regs.get .rsi + wordOffset n) =
      (byteView s.mem).read64 (s.regs.get .rsi + wordOffset n) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  exact (show 8 * n ≤ 128 by omega).trans (ready.separate ⟨n, fit⟩ j)

private theorem nextIndex : ∀ n : Fin 16,
    BitVec.ofNat 64 n.val + 1#64 = BitVec.ofNat 64 (n.val + 1) ∧
      (BitVec.ofNat 64 (n.val + 1) < 16#64 ↔ n.val + 1 ≠ 16) := by
  decide +kernel

attribute [local irreducible] run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem unpackRun_effect (s : Cpu) (input : UnpackInput s) (n : Nat) (bound : n ≤ 16) :
    UnpackRunView s (unpackRun s n) n := by
  induction n with
  | zero =>
    refine ⟨rfl, input.index, rfl, rfl, rfl, input.ready, ?_⟩
    simp [unpackRun]
  | succ n ih =>
    let mid := unpackRun s n
    let core := run unpackWord mid
    let next := run unpackWordLatch core
    have prev := ih (by omega)
    have word := unpackWord_effect mid prev.ready
    have read : readAddress mid = s.regs.get .rsi + wordOffset n := by
      rw [indexed_read, prev.source, prev.index, index_word]
    have store : writeAddress mid = s.regs.get .rsp + wordOffset n := by
      rw [indexed_write, prev.stack, prev.index, index_word]
    have value : loadedWord mid = initialWords s n := by
      rw [loadedWord, read, prev.memory, inputWord_unmodified s input n (by omega), reverse_read64_be]
      rfl
    have back : core.rip + 9#64 + (-20#64) = s.rip := by
      rw [show core.rip = _ from word.pc, prev.pc, if_neg (by omega), BitVec.add_zero,
        BitVec.add_assoc s.rip, BitVec.add_assoc s.rip]
      simp
    have branch := indexLatch_effect core word.live 16#64 (-20#64)
        (by rw [back]; exact input.canonicalEntry)
    rw [← unpackLatch_same] at branch
    have coreIndex : core.regs.get .rbp = mid.regs.get .rbp := by
      rw [show core.regs = _ from word.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rbp)]
    have nextRegs : next.regs = core.regs.set .rbp (BitVec.ofNat 64 (n + 1)) := by
      rw [branch.1, coreIndex, prev.index, (nextIndex ⟨n, by omega⟩).1]
    have keeps (r : GPR) (indexReg : .rbp ≠ r) (valueReg : .rax ≠ r) :
        next.regs.get r = mid.regs.get r := by
      rw [nextRegs, Regs.get_set_ne _ _ _ _ indexReg, show core.regs = _ from word.registers,
        Regs.get_set_ne _ _ _ _ valueReg]
    change UnpackRunView s next (n + 1)
    refine ⟨?_, ?_, (keeps .rsp (by decide) (by decide)).trans prev.stack,
      (keeps .rsi (by decide) (by decide)).trans prev.source,
      (keeps .rdi (by decide) (by decide)).trans prev.hash, branch.2.2.1, ?_⟩
    · rw [branch.2.1, show byteView core.mem = _ from word.memory, prev.memory, store, value]
      rfl
    · rw [nextRegs, Regs.get_set_same]
    · rw [branch.2.2.2, coreIndex, prev.index, (nextIndex ⟨n, by omega⟩).1,
        show core.rip = _ from word.pc, prev.pc,
        if_neg (by omega), BitVec.add_zero, BitVec.add_assoc s.rip, BitVec.add_assoc s.rip]
      simp only [(nextIndex ⟨n, by omega⟩).2]
      by_cases last : n + 1 = 16 <;> simp [last]

theorem unpackRun_reference (s : Cpu) (input : UnpackInput s) :
    StoredSchedule (byteView (unpackRun s 16).mem) (s.regs.get .rsp) (initialBlock s).toArray := by
  intro i hi
  have fit : i < 16 := by simpa [initialBlock] using hi
  rw [(unpackRun_effect s input 16 (by decide)).memory, wordOffset,
    writeWords_word _ _ _ 16 i fit (by decide)]
  rw [getElem!_pos (initialBlock s).toArray i hi]
  simp [initialBlock]

end Crypto.SHA512Block.X86_64
