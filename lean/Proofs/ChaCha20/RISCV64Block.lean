import Proofs.ChaCha20.RISCV64BlockStores
import Proofs.ChaCha20.RISCV64BlockReturn
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)
open Crypto.ARM64.Imported (read32_of_cells)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (aligned_link)

def runBlock (cpu : CPU) : CPU :=
  let loaded := execute loadCode (execute saveCode cpu)
  let rounded := runLoop 10 loaded
  execute restoreCode (execute feedCode rounded)

def key (s : CPU) := s.reg keyReg
def nonce (s : CPU) := s.reg nonceReg
def counter (s : CPU) : BitVec 32 := s.mem.read32 (s.reg counterReg)
def destination (s : CPU) := s.reg outputReg

structure BlockEntry (cpu : CPU) : Prop where
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  readsAwayFromOutput : initialReadsOutside cpu
  keyOutsideFrame : ∀ i < 32, 96 ≤ (key cpu + BitVec.ofNat 64 i - frameBase cpu).toNat
  counterOutsideFrame : ∀ i < 4, 96 ≤ (cpu.reg counterReg + BitVec.ofNat 64 i - frameBase cpu).toNat
  nonceOutsideFrame : ∀ i < 12, 96 ≤ (nonce cpu + BitVec.ofNat 64 i - frameBase cpu).toNat
  frameOutsideOutput : ∀ i < 96, 64 ≤ (frameBase cpu + BitVec.ofNat 64 i - destination cpu).toNat

structure BlockResult (cpu out : CPU) : Prop where
  output : readBytes out.mem (destination cpu) 64 =
    Crypto.Reference.chacha20Block (readBytes cpu.mem (key cpu) 32) (UInt32.ofBitVec (counter cpu))
      (readBytes cpu.mem (nonce cpu) 12)
  status : out.reg keyReg = 0#64
  returns : out.pc = cpu.reg 1#5
  stack : out.reg 2#5 = cpu.reg 2#5
  saved : ∀ i < 12, out.reg (stackWord i) = cpu.reg (stackWord i)
  exterior : ∀ a, 96 ≤ (a - frameBase cpu).toNat → 64 ≤ (a - destination cpu).toNat →
    out.mem.cells a = cpu.mem.cells a

private theorem register_unchanged :
    ∀ r ∈ ([1#5, 2#5, keyReg, nonceReg, counterReg, outputReg] : List Reg),
      r ≠ 6#5 ∧ r ≠ 7#5 ∧ protectedRegister r := by
  unfold protectedRegister
  decide +kernel

private theorem byte_view (before after : Arm64.Memory) (base : Addr) (n : Nat)
    (agree : ∀ i < n, after.cells (base + BitVec.ofNat 64 i) = before.cells (base + BitVec.ofNat 64 i)) :
    readBytes after base n = readBytes before base n := by
  apply Vector.ext
  intro i hi
  simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, agree i hi]

attribute [local irreducible] execute runLoop

set_option maxHeartbeats 4400000 in
theorem block_serial (cpu : CPU) (entry : BlockEntry cpu) :
    BlockResult cpu (runBlock cpu) := by
  let saved := execute saveCode cpu
  let loaded := execute loadCode saved
  let mixed := runLoop 10 loaded
  let fed := execute feedCode mixed
  let out := execute restoreCode fed
  have prologue := save_effect cpu
  change saved = _ at prologue
  have sm : saved.mem = savedMemory cpu := by rw [prologue]
  have sp : saved.reg 2#5 = frameBase cpu := by
    rw [prologue]
    change (cpu.put 2#5 (frameBase cpu)).reg 2#5 = _
    simp (config := { decide := true })
  have saveReg (r : Reg) (notSP : r ≠ 2#5) : saved.reg r = cpu.reg r := by
    rw [prologue]
    change (cpu.put 2#5 (frameBase cpu)).reg r = _
    rw [Crypto.RISCV64.reg_put, if_neg notSP]
    split
    · rename_i zero
      rw [zero]
      rfl
    · rfl
  have init := load_effect saved
  change readWords loaded = _ ∧ loaded.pc = _ ∧ loaded.mem = _ ∧ loaded.reg 6#5 = _ ∧ _ at init
  have loop := loop_effect 10 (by decide) loaded init.2.2.2.1
  change readWords mixed = _ ∧ mixed.pc = _ ∧ mixed.reg 6#5 = _ ∧ mixed.mem = _ ∧ _ at loop
  have mixMem := (loop.2.2.2.1.trans init.2.2.1).trans sm
  have keepMix (r : Reg) (member : r ∈ ([1#5, 2#5, keyReg, nonceReg, counterReg, outputReg] : List Reg)) :
      mixed.reg r = saved.reg r := by
    have ok := register_unchanged r member
    exact (loop.2.2.2.2 r ok.2.2 ok.1).trans (init.2.2.2.2 r ok.2.2 ok.1)
  have stack := (keepMix 2#5 (by simp)).trans sp
  have aKey := (keepMix keyReg (by simp)).trans (saveReg keyReg (by decide))
  have aNonce := (keepMix nonceReg (by simp)).trans (saveReg nonceReg (by decide))
  have aCounter := (keepMix counterReg (by simp)).trans (saveReg counterReg (by decide))
  have output := (keepMix outputReg (by simp)).trans (saveReg outputReg (by decide))
  have separate : initialReadsOutside mixed := by
    unfold initialReadsOutside
    rw [aKey, aNonce, aCounter, output]
    exact entry.readsAwayFromOutput
  have feed := feed_effect mixed separate
  change fed.mem = _ ∧ fed.pc = _ ∧ _ at feed
  have serialized := feed_serialized mixed separate
  change readBytes fed.mem _ _ = _ at serialized
  have keepFed (r : Reg) (member : r ∈ ([1#5, 2#5, keyReg, nonceReg, counterReg, outputReg] : List Reg)) :
      fed.reg r = saved.reg r := by
    have ok := register_unchanged r member
    exact (feed.2.2 r ok.2.1 ok.2.2.2).trans (keepMix r member)
  have spFed := (keepFed 2#5 (by simp)).trans sp
  have lrFed := (keepFed 1#5 (by simp)).trans (saveReg 1#5 (by decide))
  have restore := restore_effect fed
  change out.mem = _ ∧ out.pc = _ ∧ out.reg 2#5 = _ ∧ _ at restore
  have keyRead : readBytes (savedMemory cpu) (key cpu) 32 = readBytes cpu.mem (key cpu) 32 := by
    apply byte_view
    intro i hi
    exact writeWords_outside _ _ _ _ _ (entry.keyOutsideFrame i hi)
  have nonceRead : readBytes (savedMemory cpu) (nonce cpu) 12 = readBytes cpu.mem (nonce cpu) 12 := by
    apply byte_view
    intro i hi
    exact writeWords_outside _ _ _ _ _ (entry.nonceOutsideFrame i hi)
  have counterRead : (savedMemory cpu).read32 (cpu.reg counterReg) = cpu.mem.read32 (cpu.reg counterReg) := by
    apply read32_of_cells
    intro i
    exact writeWords_outside _ _ _ _ _ (entry.counterOutsideFrame i.val i.isLt)
  change BlockResult cpu out
  refine ⟨?_, restore.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · simp only [key, nonce, counter, destination] at keyRead nonceRead ⊢
    rw [restore.1, ← output, serialized, loop.1, init.1, mixMem, aKey, aNonce, aCounter,
      sm, saveReg keyReg (by decide), saveReg nonceReg (by decide), saveReg counterReg (by decide),
      counterRead, read_initial, keyRead, nonceRead, ← block_from_rounds]
  · rw [restore.2.1, lrFed, aligned_link _ entry.returnAligned]
  · rw [restore.2.2.1, spFed, frameBase, BitVec.sub_add_cancel]
  · intro i hi
    rw [restore.2.2.2.1 i hi, spFed]
    trans (savedMemory cpu).read64 (frameBase cpu + BitVec.ofNat 64 (8 * i))
    · apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, feed.1, mixMem]
      apply storeWords_outside _ _ _ _ (by decide)
      rw [output]
      exact entry.frameOutsideOutput _ (by have := j.isLt; omega)
    · exact writeWords_word _ _ _ _ _ hi (by decide)
  · intro a pastFrame pastOutput
    rw [restore.1, feed.1, mixMem, output, storeWords_outside _ _ _ _ (by decide) a pastOutput]
    exact writeWords_outside _ _ _ _ _ pastFrame

end Crypto.ChaCha20.RISCV64
