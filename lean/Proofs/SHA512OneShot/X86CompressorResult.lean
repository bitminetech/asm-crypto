import Proofs.SHA512OneShot.X86CompressorTrace

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.X86_64 (savedReg byteView byteView_read byteView_read64 byteView_write64 read64_write64)
open Crypto.ARM64.Imported (read8_of_cell write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory frame_saved_word
  frame_saved_outside restoredState restored_stack_and_link restored_register restored_live store64_outside)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution enteredCaller entered_caller_state caller_leave_execution)
open Crypto.SHA512Block.X86_64
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Digest (stateWords_injective)

structure CompressorInput (s : Cpu) (blocks : List Block) : Prop where
  live : s.ms = none
  value : s.regs.get .rdx = BitVec.ofNat 64 blocks.length
  fits : blocks.length < 2^64
  skip : s.regs.get .rdx = 0#64 → canonical (s.rip + 1112#64) = true
  ready : LoopInputs blocks (blockStart blocks.length s)
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  hashAway : ∀ i < 64, 696 ≤ (hashAddress s + BitVec.ofNat 64 i - callerStack s 648#64).toNat
  saveAway : ∀ i : Fin 6, ∀ j : Fin 8,
    64 ≤ (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val - hashAddress s).toNat
  linkAway : ∀ j : Fin 8, 64 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - hashAddress s).toNat

structure CompressorStart (s out : Cpu) (blocks : List Block) : Prop where
  stack : out.regs.get .rsp = callerStack s 648#64
  context : hashAddress out = hashAddress s
  live : out.ms = none
  count : blocks ≠ [] → out.mem.readSize .q (frameCount out) = BitVec.ofNat 64 blocks.length
  outside : ∀ p, 696 ≤ (p - callerStack s 648#64).toNat → out.mem.read p = s.mem.read p
  saved : ∀ i : Fin 6, out.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i)

theorem callerSavedBase (s : Cpu) : savedBase s = callerStack s 648#64 + 648#64 := by
  unfold savedBase callerStack
  rw [BitVec.sub_add_cancel]

private theorem pushedOutside (s : Cpu) (p : Val) (outside : 48 ≤ (p - savedBase s).toNat) :
    (pushedMemory s 6).read p = s.mem.read p := by
  have initial := frame_saved_outside .entry s p outside
  rwa [frame_saved_memory] at initial

set_option maxRecDepth 8192 in
theorem compressorStart (s : Cpu) (blocks : List Block) (ready : CompressorInput s blocks) :
    CompressorStart s (blockStart blocks.length s) blocks := by
  let saved := blockSaved s
  let passed := blockPassed s
  let start := blockStart blocks.length s
  have savedEq : saved = enteredCaller s 648#64 7 := caller_enter_execution s _ _ ready.live
  have init := entered_caller_state s 648#64 7
  have alive : saved.ms = none := by rw [savedEq, init.1]; exact ready.live
  have atPC : saved.rip = s.rip + 17#64 := by rw [savedEq, init.2.1]; rfl
  have regs : saved.regs = s.regs.set .rsp (callerStack s 648#64) := by rw [savedEq, init.2.2.1]
  have count : saved.regs.get .rdx = s.regs.get .rdx := by rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
  have branch := blockGate_effect saved alive (fun zero => by
    rw [atPC, BitVec.add_assoc]
    exact ready.skip (count.symm.trans zero))
  have current : passed.regs = s.regs.set .rsp (callerStack s 648#64) := branch.registers.trans regs
  have memory : passed.mem = pushedMemory s 6 := by rw [show passed.mem = _ from branch.memory, savedEq, init.2.2.2]
  have sp : passed.regs.get .rsp = callerStack s 648#64 := by rw [current, Regs.get_set_same]
  have hash : hashAddress passed = hashAddress s := by unfold hashAddress; rw [current, Regs.get_set_ne _ _ _ _ (by decide)]
  have stored (i : Fin 6) : passed.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by rw [memory, ← frame_saved_memory .entry]; exact frame_saved_word .entry s i
  have keep (p : Val) (apart : 696 ≤ (p - callerStack s 648#64).toNat) :
      passed.mem.read p = s.mem.read p := by
    rw [memory]
    apply pushedOutside
    rw [callerSavedBase]
    exact Crypto.SHA512OneShot.frameOffset _ _ 648 696 48 (by decide) (by decide) apart
  by_cases empty : blocks = []
  · subst blocks
    change CompressorStart s passed []
    exact ⟨sp, hash, branch.live, fun h => False.elim (h rfl), keep, stored⟩
  · have nonzero : blocks.length ≠ 0 := fun n => empty (List.length_eq_zero_iff.mp n)
    rw [blockStart, if_neg nonzero]
    have effect := spill_effect passed branch.live
    have word : passed.regs.get .rdx = BitVec.ofNat 64 blocks.length := by
      rw [current, Regs.get_set_ne _ _ _ _ (by decide)]
      exact ready.value
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [effect]; exact sp
    · rw [effect]; exact hash
    · rw [effect]; exact branch.live
    · intro _
      rw [effect]
      exact (read64_write64 _ _ _).trans word
    · intro p apart
      rw [effect, store64_outside]
      · exact keep p apart
      · rw [frameCount, sp]
        exact Crypto.SHA512OneShot.frameOffset _ _ 640 696 8 (by decide) (by decide) apart
    · intro i
      rw [effect, ← stored i, byteView_read64, byteView_read64, byteView_write64]
      apply read64_eq_of_cells
      intro j
      apply write64_cells_outside
      rw [frameCount, sp, callerSavedBase, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.sub_sub,
        BitVec.add_comm (callerStack s 648#64), BitVec.add_sub_cancel]
      exact (show ∀ i : Fin 6, ∀ j : Fin 8,
        8 ≤ (648#64 + (BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val) - 640#64).toNat by decide +kernel) i j

structure CompressorResult (s out : Cpu) (blocks : List Block) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  cursor : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  digest : ∀ i : Fin 8, out.mem.readSize .q (hashAddress s + BitVec.ofNat 64 (8 * i.val)) =
    (blocks.foldl (fun h b => compress b h) (inputHash s)).words.get i
  outside : ∀ p, 696 ≤ (p - callerStack s 648#64).toNat → 64 ≤ (p - hashAddress s).toNat →
    out.mem.read p = s.mem.read p
  live : out.ms = none

private theorem byteCells {a b : Mem} {p : Val} (same : a.read p = b.read p) :
    (byteView a).cells p = (byteView b).cells p := by
  simp [byteView, Arm64.Memory.ofFn, same]

private theorem addressSource (s : Cpu) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.readSize .q (hashAddress s + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

private theorem nestedSlot (base : Val) (i : Fin 6) (j : Fin 8) :
    648 ≤ (base + 648#64 + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val - base).toNat := by
  rw [BitVec.add_assoc base, BitVec.add_assoc base, BitVec.add_comm base, BitVec.add_sub_cancel]
  exact (show ∀ i : Fin 6, ∀ j : Fin 8, 648 ≤
    ((648#64 + BitVec.ofNat 64 (savedOffset i)) + BitVec.ofNat 64 j.val).toNat by decide +kernel) i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem runCompressor_result (s : Cpu) (blocks : List Block) (ready : CompressorInput s blocks) :
    CompressorResult s (runCompressor blocks.length s) blocks := by
  let start := blockStart blocks.length s
  let finish := compressorEnd blocks.length s
  have entry := compressorStart s blocks ready
  have body : BlockLoopFrame start finish ∧ inputHash finish =
      blocks.foldl (fun h block => compress block h) (inputHash start) := by
    by_cases empty : blocks = []
    · subst blocks
      exact ⟨⟨rfl, rfl, entry.live, fun _ _ _ => rfl⟩, rfl⟩
    · exact ⟨runBlocks_frame blocks start ready.ready entry.live (entry.count empty),
        runBlocks_hash blocks start ready.ready entry.live (entry.count empty)⟩
  have stack : finish.regs.get .rsp = callerStack s 648#64 := body.1.stack.trans entry.stack
  have context : hashAddress finish = hashAddress s := body.1.context.trans entry.context
  have before : inputHash start = inputHash s := by
    apply stateWords_injective
    apply Vector.ext
    intro k fits
    let i : Fin 8 := ⟨k, fits⟩
    change (inputHash start).words.get i = (inputHash s).words.get i
    rw [addressSource, addressSource, show hashAddress start = _ from entry.context, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply byteCells
    apply entry.outside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ready.hashAway _ (by have := i.isLt; have := j.isLt; omega)
  have word : finish.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    let p := s.regs.get .rsp + BitVec.ofNat 64 j.val
    have early : 696 ≤ (p - callerStack s 648#64).toNat := by
      have sp : s.regs.get .rsp = callerStack s 648#64 + 696#64 := by
        unfold callerStack
        rw [BitVec.sub_sub, show 48#64 + 648#64 = 696#64 from rfl, BitVec.sub_add_cancel]
      have eq : p = callerStack s 648#64 + 696#64 + BitVec.ofNat 64 j.val := congrArg (· + BitVec.ofNat 64 j.val) sp
      rw [eq]
      rw [BitVec.add_assoc, BitVec.add_comm (callerStack s 648#64), BitVec.add_sub_cancel]
      exact (show ∀ j : Fin 8, 696 ≤ (696#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j
    have last := body.1.outside p (by rw [show start.regs.get .rsp = _ from entry.stack]; exact (by decide : 648 ≤ 696).trans early)
      (by rw [show hashAddress start = _ from entry.context]; exact ready.linkAway j)
    exact last.trans (byteCells (entry.outside p early))
  have saved (i : Fin 6) : finish.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
    rw [← entry.saved i, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply body.1.outside
    · rw [show start.regs.get .rsp = _ from entry.stack, callerSavedBase]
      exact nestedSlot _ i j
    · rw [show hashAddress start = _ from entry.context]
      exact ready.saveAway i j
  have linkBase : finish.regs.get .rsp + 648#64 + 48#64 = s.regs.get .rsp := by
    rw [stack, ← callerSavedBase, savedBase, BitVec.sub_add_cancel]
  have canonicalReturn : canonical (finish.mem.readSize .q (finish.regs.get .rsp + 648#64 + 48#64)) = true := by
    rw [linkBase, word]
    exact ready.returnCanonical
  have pop : runCompressor blocks.length s = restoredState finish 648#64 7 :=
    caller_leave_execution finish 648#64 7 body.1.live canonicalReturn
  have exit := restored_stack_and_link finish 648#64 7
  rw [pop]
  refine ⟨?_, ?_, ?_, ?_, ?_, (restored_live _ _ _).trans body.1.live⟩
  · rw [exit.1, BitVec.add_assoc, show 56#64 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, ← BitVec.add_assoc, linkBase]
  · rw [exit.2.1, linkBase, word]
  · intro i
    rw [restored_register, stack, ← callerSavedBase]
    exact saved i
  · intro i
    rw [exit.2.2, ← context, ← addressSource, body.2, before]
  · intro p away hashAway
    rw [exit.2.2]
    have keep := body.1.outside p
      (by rw [show start.regs.get .rsp = _ from entry.stack]; exact (by decide : 648 ≤ 696).trans away)
      (by rw [show hashAddress start = _ from entry.context]; exact hashAway)
    exact (read8_of_cell p keep).trans (entry.outside p away)

end Crypto.SHA512OneShot.X86_64
