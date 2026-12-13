import Proofs.Poly1305.X86BlockLoop
import Proofs.Poly1305.X86BlocksFinish
import Proofs.Poly1305.Tag

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.HMACSHA256.X86_64 (restoredState restored_register restored_stack_and_link restored_live
  savedBase savedOffset frame_saved_word)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (address_delta read8_of_cell)

def inputCount (s : Cpu) : Nat := (blocksCountWord s).toNat

def blocksPath (n : Nat) : List Instr := blocksEnter ++ blockLoop n ++ zeroGuard ++ blocksFinish

structure BlocksEntry (s : Cpu) (pad : Bool) : Prop where
  live : s.ms = none
  codeAddress : ∀ i < blocksSize, canonical (s.rip + BitVec.ofNat 64 i) = true
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  stateScratch : ∀ i < 64, 72 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i - stackFloor s).toNat
  sourceScratch : ∀ i < inputCount s, 72 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - stackFloor s).toNat
  savedState : ∀ i < 56, 24 ≤ (savedBase s + BitVec.ofNat 64 i - s.regs.get .rdi).toNat
  controlScratch : ∀ i < 16, 72 ≤ (s.regs.get .rdx + BitVec.ofNat 64 i - stackFloor s).toNat
  padBit : blocksPadWord s = BitVec.ofNat 64 pad.toNat
  reduced : stateAccumulator (byteView s.mem) (s.regs.get .rdi) < 4 * radix ^ 2 + radix
  lowKey : (limb s 3).toNat < 2 ^ 60
  highKey : (limb s 4).toNat < 2 ^ 60
  keyAligned : (limb s 4).toNat % 4 = 0
  scale : (limb s 5).toNat = (limb s 4).toNat + (limb s 4).toNat / 4

structure BlocksSerial (before after : Cpu) (pad : Bool) : Prop where
  exactAccumulator : stateAccumulator (byteView after.mem) (before.regs.get .rdi) =
    nativeAbsorb (limb before 3).toNat (limb before 4).toNat
      (stateAccumulator (byteView before.mem) (before.regs.get .rdi))
      (messageChunks (messageAt (byteView before.mem) (before.regs.get .rsi) (inputCount before))) pad
  reference : stateAccumulator (byteView after.mem) (before.regs.get .rdi) % modulus =
    absorb (packWords (limb before 3) (limb before 4)) (stateAccumulator (byteView before.mem) (before.regs.get .rdi))
      (paddedBlocks (messageAt (byteView before.mem) (before.regs.get .rsi) (inputCount before)) pad) % modulus
  reduced : stateAccumulator (byteView after.mem) (before.regs.get .rdi) < 4 * radix ^ 2 + radix
  returns : after.rip = before.mem.readSize .q (before.regs.get .rsp)
  status : after.regs.get .rax = 0#64
  stack : after.regs.get .rsp = before.regs.get .rsp + 8#64
  live : after.ms = none
  saved : ∀ i : Fin 6, after.regs.get (savedReg i) = before.regs.get (savedReg i)
  frame : ∀ p, 72 ≤ (p - stackFloor before).toNat → 24 ≤ (p - before.regs.get .rdi).toNat →
    after.mem.read p = before.mem.read p

theorem savedBase_offset (s : Cpu) : savedBase s = stackFloor s + 24#64 := by
  simp only [savedBase, stackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem link_offset (s : Cpu) : s.regs.get .rsp = savedBase s + 48#64 := by
  rw [savedBase, BitVec.sub_add_cancel]

attribute [local irreducible] blocksEnter zeroGuard blocksFinish blocksStore restoredState execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem run_blocks (s : Cpu) (pad : Bool) (entry : BlocksEntry s pad) :
    BlocksSerial s (execute (blocksPath (inputCount s)) s) pad := by
  let start := execute blocksEnter s
  have initial := enter_blocks s entry.live (fun i hi => entry.stateScratch i (by omega)) entry.controlScratch
  have startCount : remaining start = inputCount s := initial.count
  have startAccumulator : blockAccumulator start = stateAccumulator (byteView s.mem) (s.regs.get .rdi) := by
    unfold blockAccumulator stateAccumulator
    rw [initial.lowAcc, initial.midAcc, initial.topAcc]
    simp [limb, byteView_read64]
  have startRegisters : BlockRegisters start pad := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [initial.lowKey]; exact entry.lowKey
    · rw [initial.highKey]; exact entry.highKey
    · rw [initial.scaled, initial.highKey]; exact entry.scale
    · rw [← byteView_read64, initial.stack, initial.pad, entry.padBit]
    · rw [startAccumulator]; exact entry.reduced
  have startMessage : messageAt (byteView start.mem) (start.regs.get .rsi) (remaining start) =
      messageAt (byteView s.mem) (s.regs.get .rsi) (inputCount s) := by
    rw [startCount, initial.source]
    apply messageAt_congr
    intro i hi
    exact initial.outside _ (entry.sourceScratch i hi)
  have targets : CycleTargets start := by
    constructor
    · rw [initial.pc]
      exact entry.codeAddress 49 (by decide)
    · rw [initial.pc, BitVec.add_assoc]
      exact entry.codeAddress 245 (by decide)
    · rw [initial.pc, BitVec.add_assoc]
      exact entry.codeAddress 106 (by decide)
    · rw [initial.pc, BitVec.add_assoc]
      exact entry.codeAddress 83 (by decide)
  let mid := execute (blockLoop (inputCount s)) start
  have loop : LoopResult start mid pad := block_loop start _ pad startCount startRegisters initial.live targets (by
    intro i hi
    rw [initial.source, initial.stack]
    exact Nat.le_trans (by decide) (entry.sourceScratch i hi))
  let ready := execute zeroGuard mid
  obtain ⟨_, testedRegs, testedMem, testedLive⟩ := zero_guard mid loop.live (by rw [loop.pc]; exact targets.done)
  have state : ready.regs.get .rdi = s.regs.get .rdi := by
    rw [testedRegs, loop.state, initial.state]
  have workspace : ready.regs.get .rsp = stackFloor s := by rw [testedRegs, loop.sp, initial.stack]
  have preStoreFrame (p : Word) (away : 16 ≤ (p - stackFloor s).toNat) :
      ready.mem.read p = start.mem.read p := by
    rw [testedMem]
    exact loop.frame p (by rwa [initial.stack])
  let saved := savedBase s
  have saveGap (i : Nat) (hi : i < 56) : 16 ≤ (saved + BitVec.ofNat 64 i - stackFloor s).toNat := by
    change 16 ≤ (savedBase s + BitVec.ofNat 64 i - stackFloor s).toNat
    rw [savedBase_offset, BitVec.add_assoc, address_delta, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have returnSlot : ready.regs.get .rsp + 72#64 = s.regs.get .rsp := by
    rw [workspace, stackFloor, BitVec.sub_add_cancel]
  have returnInput : ready.mem.readSize .q (ready.regs.get .rsp + 72#64) =
      s.mem.readSize .q (s.regs.get .rsp) := by
    rw [returnSlot]
    apply Mem.readN_congr
    intro i hi
    change i < 8 at hi
    apply Eq.trans (preStoreFrame _ (by rw [link_offset s, BitVec.add_assoc, ← BitVec.ofNat_add]; exact saveGap _ (by omega)))
    apply initial.outside
    rw [← returnSlot, workspace, BitVec.add_assoc, address_delta, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have disjoint : ∀ i < 3, ∀ a b : Fin 8, ready.regs.get .rsp + 72#64 + BitVec.ofNat 64 a.val ≠
      ready.regs.get .rdi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b.val := by
    intro i hi a b eq
    rw [returnSlot, link_offset s, BitVec.add_assoc, ← BitVec.ofNat_add, state] at eq
    have outside := entry.savedState (48 + a.val) (by have := a.isLt; omega)
    rw [eq, BitVec.add_assoc, address_delta, BitVec.toNat_add] at outside
    simp only [BitVec.toNat_ofNat] at outside
    have := b.isLt
    omega
  let stored := execute blocksStore ready
  obtain ⟨written, storedRegs, storedLive, _⟩ := blocks_store ready testedLive
  let out := restoredState (statusSet stored) 24#64 4
  have finished : execute blocksFinish ready = out :=
    finish_blocks ready testedLive (by rw [returnInput]; exact entry.link) disjoint
  obtain ⟨returnStack, returnPC, outMem⟩ := restored_stack_and_link (statusSet stored) 24#64 4
  have storedStack : (statusSet stored).regs.get .rsp = ready.regs.get .rsp := by
    change (stored.regs.set .rax 0#64).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), storedRegs]
  have status : out.regs.get .rax = 0#64 := by
    rw [Crypto.HMACSHA256.X86_64.restored_status]
    change (stored.regs.set .rax 0#64).get .rax = _
    exact Regs.get_set_same _ _ _
  have outBytes : byteView out.mem = writeWords (byteView ready.mem) (s.regs.get .rdi) (accumulatorDigit ready) 3 := by
    rw [outMem]
    change byteView (execute blocksStore ready).mem = _
    rw [written, state]
  have storedFrame (p : Word) (away : 24 ≤ (p - s.regs.get .rdi).toNat) :
      stored.mem.read p = ready.mem.read p := by
    have same : (byteView stored.mem).cells p = (byteView ready.mem).cells p := by
      rw [written, state]
      exact writeWords_outside _ _ _ 3 _ away
    exact read8_of_cell p same
  have keepSlot (i : Nat) (hi : i < 56) : stored.mem.read (saved + BitVec.ofNat 64 i) =
      start.mem.read (saved + BitVec.ofNat 64 i) :=
    (storedFrame _ (entry.savedState i hi)).trans (preStoreFrame _ (saveGap i hi))
  have acc : stateAccumulator (byteView out.mem) (s.regs.get .rdi) = blockAccumulator mid := by
    unfold stateAccumulator blockAccumulator
    rw [outBytes]
    have word (i : Nat) (hi : i < 3) :
        (writeWords (byteView ready.mem) (s.regs.get .rdi) (accumulatorDigit ready) 3).read64
          (s.regs.get .rdi + BitVec.ofNat 64 (8 * i)) = accumulatorDigit ready i :=
      writeWords_word _ _ _ 3 i hi (by decide)
    have w0 : (writeWords (byteView ready.mem) (s.regs.get .rdi) (accumulatorDigit ready) 3).read64
        (s.regs.get .rdi) = accumulatorDigit ready 0 := by simpa using word 0 (by decide)
    have w1 := word 1 (by decide)
    have w2 := word 2 (by decide)
    rw [w0, w1, w2]
    simp only [accumulatorDigit, if_pos rfl, if_neg (by decide : ¬1 = 0),
      if_neg (by decide : ¬2 = 0), if_neg (by decide : ¬2 = 1)]
    change accValue ((execute zeroGuard mid).regs.get .r8) ((execute zeroGuard mid).regs.get .r9)
      ((execute zeroGuard mid).regs.get .r10) = _
    rw [testedRegs]
  have exactResult : stateAccumulator (byteView out.mem) (s.regs.get .rdi) =
      nativeAbsorb (limb s 3).toNat (limb s 4).toNat (stateAccumulator (byteView s.mem) (s.regs.get .rdi))
        (messageChunks (messageAt (byteView s.mem) (s.regs.get .rsi) (inputCount s))) pad := by
    rw [acc, loop.acc, initial.lowKey, initial.highKey, startAccumulator, startMessage]
  rw [blocksPath, execute_append, execute_append, execute_append]
  change BlocksSerial s (execute blocksFinish ready) pad
  rw [finished]
  refine ⟨exactResult, ?_, by rw [acc]; exact loop.reduced, ?_, status, ?_, restored_live _ _ _ |>.trans storedLive, ?_, ?_⟩
  · rw [exactResult, nativeBlocks_refines _ _ _ _ _ entry.keyAligned]
    rfl
  · rw [returnPC, storedStack, BitVec.add_assoc, show (24#64 + 48#64 : Word) = 72#64 by decide, returnSlot]
    apply Mem.readN_congr
    intro i hi
    change i < 8 at hi
    have address : s.regs.get .rsp + BitVec.ofNat 64 i = saved + BitVec.ofNat 64 (48 + i) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← link_offset s]
    have preserved : stored.mem.read (s.regs.get .rsp + BitVec.ofNat 64 i) =
        start.mem.read (s.regs.get .rsp + BitVec.ofNat 64 i) := by
      rw [address]
      exact keepSlot (48 + i) (by omega)
    change (stored.mem.read _) = _
    rw [preserved]
    apply initial.outside
    rw [← returnSlot, workspace, BitVec.add_assoc, address_delta, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [returnStack, storedStack, workspace, stackFloor, BitVec.add_assoc]
    exact show s.regs.get .rsp - 72#64 + 80#64 = _ by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
  · intro i
    rw [show out = restoredState (statusSet stored) 24#64 4 from rfl, restored_register, storedStack, workspace, ← savedBase_offset]
    trans start.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i))
    · apply Mem.readN_congr
      intro j hj
      change j < 8 at hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact keepSlot _ (by have := i.isLt; omega)
    · rw [initial.memory]
      change ((enteredStack s).mem.writeSize .q (stackFloor s + 16#64) ((padLoaded (enteredStack s)).regs.get .rcx)).readSize
        .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = _
      rw [show (enteredStack s).mem = _ from entered_mem s]
      have before := frame_saved_word .entry s i
      rw [Crypto.HMACSHA256.X86_64.frame_saved_memory] at before
      trans (Crypto.HMACSHA256.X86_64.pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i))
      · apply Mem.readN_congr
        intro j hj
        change j < 8 at hj
        apply Crypto.HMACSHA256.X86_64.store64_outside
        rw [savedBase_offset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.sub_sub, address_delta,
          BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add]
        simp only [BitVec.toNat_ofNat]
        have := i.isLt
        unfold savedOffset
        omega
      · exact before
  · intro p outsideScratch outsideState
    rw [outMem]
    change stored.mem.read p = _
    rw [storedFrame p outsideState]
    exact (preStoreFrame p (Nat.le_trans (by decide) outsideScratch)).trans (initial.outside p outsideScratch)

end Crypto.Poly1305.X86_64
