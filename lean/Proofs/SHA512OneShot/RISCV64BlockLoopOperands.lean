import Proofs.SHA512OneShot.RISCV64BlockLoopResult

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Reference.SHA512Block (Block roundConstant)
open Crypto.SHA512Block.RISCV64

def sourceAt (s : CPU) (i : Nat) : Addr := s.reg 11#5 + BitVec.ofNat 64 (128 * i)
def constantsAt (s : CPU) : Addr := s.pc + 0x5ca#64

/-- Message and table operands at the entry to the compressor's repeated
setup, before any working-word slots are written. -/
structure LoopOperands (s : CPU) (blocks : List Block) : Prop where
  count : s.reg 12#5 = BitVec.ofNat 64 blocks.length
  hashOutside : ∀ j < 64, 640 ≤ (s.reg 10#5 + BitVec.ofNat 64 j - s.reg 2#5).toNat
  tableOutside : ∀ j < 640, 640 ≤ (constantsAt s + BitVec.ofNat 64 j - s.reg 2#5).toNat
  tableHashApart : ∀ j < 640, 64 ≤ (constantsAt s + BitVec.ofNat 64 j - s.reg 10#5).toNat
  constants : ∀ i : Fin 80, s.mem.read64 (constantsAt s + wordOffset i.val) = roundConstant i
  blockOutside : ∀ i : Fin blocks.length, ∀ j < 128,
    640 ≤ (sourceAt s i.val + BitVec.ofNat 64 j - s.reg 2#5).toNat
  blockHashApart : ∀ i : Fin blocks.length, ∀ j < 128,
    64 ≤ (sourceAt s i.val + BitVec.ofNat 64 j - s.reg 10#5).toNat
  words : ∀ i : Fin blocks.length, ∀ j : Fin 16,
    messageWord s.mem (sourceAt s i.val) j.val = (blocks.get i).get j

private theorem initialSource (s : CPU) : sourceAt s 0 = s.reg 11#5 := by
  simp [sourceAt]

theorem firstOperand (s : CPU) (block : Block) (rest : List Block)
    (ready : LoopOperands s (block :: rest)) : CoreInput (execute blockSetup s) block := by
  let prep := execute blockSetup s
  have setup := blockSetup_effect s
  have sp : prep.reg 2#5 = s.reg 2#5 := setup.2.2.2.2 _ (by decide) (by decide)
  have hash : prep.reg 10#5 = s.reg 10#5 := setup.2.2.2.2 _ (by decide) (by decide)
  have input : prep.reg 11#5 = sourceAt s 0 :=
    (setup.2.2.2.2 _ (by decide) (by decide)).trans (initialSource s).symm
  have table : prep.pc + 0x5c6#64 = constantsAt s := by
    rw [show prep.pc = _ from setup.2.2.1, BitVec.add_assoc]
    rfl
  refine ⟨⟨?_⟩, setup.2.1, setup.1.trans sp.symm,
    ?_, ?_, ?_, ?_⟩
  · intro i bound
    rw [input, show prep.reg 25#5 = _ from setup.1]
    exact (by decide : 128 ≤ 640).trans (ready.blockOutside ⟨0, by simp⟩ i bound)
  · intro i
    rw [input, show prep.mem = _ from setup.2.2.2.1]
    exact ready.words ⟨0, by simp⟩ i
  · intro i bound
    rw [hash, sp]
    exact ready.hashOutside i bound
  · intro i bound
    rw [table, sp]
    exact ready.tableOutside i bound
  · intro i
    rw [table, show prep.mem = _ from setup.2.2.2.1]
    exact ready.constants i

private theorem inputBytes_preserved (m n : Memory) (p : Addr) (size : Nat)
    (same : ∀ i < size, m.read8 (p + BitVec.ofNat 64 i) = n.read8 (p + BitVec.ofNat 64 i)) :
    inputBytes m p size = inputBytes n p size := by
  induction size generalizing p with
  | zero => rfl
  | succ size ih =>
    have head : m.read8 p = n.read8 p := by simpa using same 0 (by omega)
    have tail (i : Nat) (bound : i < size) :
        m.read8 (p + 1#64 + BitVec.ofNat 64 i) = n.read8 (p + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 1 = 1#64 by rfl, ← BitVec.ofNat_add]
      exact same _ (by omega)
    simp only [inputBytes, head, ih _ tail]

set_option maxRecDepth 8192 in
theorem nextOperands (s : CPU) (block : Block) (rest : List Block)
    (ready : LoopOperands s (block :: rest)) (fit : rest.length < 2 ^ 64)
    (more : rest ≠ []) : LoopOperands (runBlock s) rest := by
  let prep := execute blockSetup s
  have setup := blockSetup_effect s
  have core := firstOperand s block rest ready
  have count : prep.reg 12#5 = BitVec.ofNat 64 (rest.length + 1) :=
    (setup.2.2.2.2 _ (by decide) (by decide)).trans ready.count
  have out := blockLatch_effect prep block core rest.length fit count
  have advance := blockLatch_messageCursor prep block core rest.length fit count
  have remaining : rest.length ≠ 0 := fun empty => more (List.length_eq_zero_iff.mp empty)
  have pc : (runBlock s).pc = s.pc := by
    rw [show (runBlock s).pc = _ from out.1, if_neg remaining, show prep.pc = _ from setup.2.2.1]
    simp [BitVec.add_assoc]
  have sp : (runBlock s).reg 2#5 = s.reg 2#5 :=
    out.2.2.2.1.trans (setup.2.2.2.2 _ (by decide) (by decide))
  have hash : (runBlock s).reg 10#5 = s.reg 10#5 :=
    out.2.2.2.2.trans (setup.2.2.2.2 _ (by decide) (by decide))
  have source : (runBlock s).reg 11#5 = s.reg 11#5 + 128#64 :=
    advance.trans (congrArg (· + 128#64) (setup.2.2.2.2 _ (by decide) (by decide)))
  have sourceNext (i : Nat) : sourceAt (runBlock s) i = sourceAt s (i + 1) := by
    unfold sourceAt
    rw [source, BitVec.add_assoc, show 128#64 = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add]
    rw [Nat.mul_succ, Nat.add_comm]
  have untouched (p : Addr) (scratch : 640 ≤ (p - s.reg 2#5).toNat)
      (digest : 64 ≤ (p - s.reg 10#5).toNat) :
      (runBlock s).mem.cells p = s.mem.cells p := by
    have holds := blockCore_outside prep block core p
    rw [show (runBlock s).mem = _ from out.2.1,
      holds (by rw [show prep.reg 2#5 = _ from setup.2.2.2.2 _ (by decide) (by decide)]; exact scratch)
        (by rw [show prep.reg 10#5 = _ from setup.2.2.2.2 _ (by decide) (by decide)]; exact digest)]
    rw [show prep.mem = _ from setup.2.2.2.1]
  refine ⟨out.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sp, hash] using ready.hashOutside
  · simpa [constantsAt, pc, sp] using ready.tableOutside
  · simpa [constantsAt, pc, hash] using ready.tableHashApart
  · intro i
    have same : constantsAt (runBlock s) = constantsAt s := congrArg (· + 0x5ca#64) pc
    rw [same, ← ready.constants i]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    have inside : 8 * i.val + j.val < 640 := by have := i.isLt; have := j.isLt; omega
    exact untouched _ (ready.tableOutside _ inside) (ready.tableHashApart _ inside)
  · intro i j bound
    rw [sourceNext, sp]
    exact ready.blockOutside ⟨i.val + 1, by simpa using Nat.succ_lt_succ i.isLt⟩ j bound
  · intro i j bound
    rw [sourceNext, hash]
    exact ready.blockHashApart ⟨i.val + 1, by simpa using Nat.succ_lt_succ i.isLt⟩ j bound
  · intro i j
    rw [sourceNext]
    let prev : Fin (block :: rest).length := ⟨i.val + 1, by simpa using Nat.succ_lt_succ i.isLt⟩
    have original := ready.words prev j
    change messageWord s.mem (sourceAt s (i.val + 1)) j.val = (rest.get i).get j at original
    let address := sourceAt s (i.val + 1) + wordOffset j.val
    have bytes : inputBytes (runBlock s).mem address 8 = inputBytes s.mem address 8 := by
      apply inputBytes_preserved
      intro k bound
      unfold address
      rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
      have inside : 8 * j.val + k < 128 := by have := j.isLt; omega
      exact read8_of_cell _ (untouched _ (ready.blockOutside prev _ inside) (ready.blockHashApart prev _ inside))
    rw [← original, messageWord, messageWord, bytes]

theorem deriveLoopInputs (s : CPU) (blocks : List Block) (ready : LoopOperands s blocks)
    (fit : blocks.length < 2 ^ 64) : LoopInputs blocks s := by
  induction blocks generalizing s with
  | nil => trivial
  | cons block rest ih =>
    refine ⟨firstOperand s block rest ready, ?_⟩
    cases rest with
    | nil => trivial
    | cons peer additional =>
      have stored : (peer :: additional).length < 2 ^ 64 := by simpa using Nat.lt_of_succ_lt fit
      exact ih _ (nextOperands s block _ ready stored (by simp)) stored

end Crypto.SHA512OneShot.RISCV64
