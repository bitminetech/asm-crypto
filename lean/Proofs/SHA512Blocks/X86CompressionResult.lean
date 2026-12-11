import Proofs.SHA512OneShot.X86BlockLoopResult
import Proofs.SHA512Blocks.X86NativeShell

namespace Crypto.SHA512Blocks.X86_64

open X86
open Crypto.X86_64 (savedReg byteView byteView_read byteView_read64 byteView_write64 read64_write64)
open Crypto.ARM64.Imported (read8_of_cell write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory frame_saved_word
  frame_saved_outside restoredState restored_stack_and_link restored_register restored_status restored_live store64_outside)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution enteredCaller entered_caller_state caller_leave_execution)
open Crypto.SHA512Block.X86_64
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Digest (stateWords_injective)

open Crypto.SHA512OneShot.X86_64 (LoopInputs BlockLoopFrame
  runBlocks runBlocks_frame runBlocks_hash)

def spillCount : List Instr := blockSetupCode.take 1

theorem spill_effect (s : Cpu) (live : s.ms = none) :
    run spillCount s = {s with mem := s.mem.writeSize .q (frameCount s) (s.regs.get .rdx), rip := s.rip + 8#64} := by
  change step ⟨.mov .q (.mem blockCountSlot) (.reg .rdx), 8⟩ s = _
  rw [Crypto.Poly1305.X86_64.step_mov _ _ _ _ live (by decide) (by decide)]
  simp [blockCountSlot, frameCount, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc_q]

def counted (s : Cpu) := step countLoad (blockSaved s)
def gated (s : Cpu) := run blockGateCode (counted s)
def start (n : Nat) (s : Cpu) := if n = 0 then gated s else run spillCount (gated s)
def computed (n : Nat) (s : Cpu) := runBlocks n (start n s)
def positioned (n : Nat) (s : Cpu) := step statusWrite (computed n s)
def returned (n : Nat) (s : Cpu) := run blockRestoreCode (positioned n s)

structure CompressorEntry (s : Cpu) (blocks : List Block) : Prop where
  live : s.ms = none
  value : s.mem.readSize .q (s.regs.get .rdx) = BitVec.ofNat 64 blocks.length
  fits : blocks.length < 2^64
  skip : s.mem.readSize .q (s.regs.get .rdx) = 0#64 → canonical (s.rip + 1115#64) = true
  countAway : ∀ j : Fin 8, 696 ≤ (s.regs.get .rdx + BitVec.ofNat 64 j.val - callerStack s 648#64).toNat
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  hashAway : ∀ i < 64, 696 ≤ (hashAddress s + BitVec.ofNat 64 i - callerStack s 648#64).toNat
  saveAway : ∀ i : Fin 6, ∀ j : Fin 8,
    64 ≤ (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val - hashAddress s).toNat
  linkAway : ∀ j : Fin 8, 64 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - hashAddress s).toNat

structure CompressorInput (s : Cpu) (blocks : List Block) extends CompressorEntry s blocks : Prop where
  ready : LoopInputs blocks (start blocks.length s)

structure CompressorStart (s out : Cpu) (blocks : List Block) : Prop where
  stack : out.regs.get .rsp = callerStack s 648#64
  context : hashAddress out = hashAddress s
  source : out.regs.get .rsi = s.regs.get .rsi
  cursor : out.rip = s.rip + (if blocks = [] then 1115#64 else 37#64)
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
theorem counted_view (s : Cpu) (live : s.ms = none)
    (countAway : ∀ j : Fin 8, 696 ≤ (s.regs.get .rdx + BitVec.ofNat 64 j.val - callerStack s 648#64).toNat) :
    counted s = { blockSaved s with
      regs := (blockSaved s).regs.set .rdx (s.mem.readSize .q (s.regs.get .rdx))
      rip := (blockSaved s).rip + 3#64 } := by
  let saved := blockSaved s
  have savedEq : saved = enteredCaller s 648#64 7 := caller_enter_execution s _ _ live
  have init := entered_caller_state s 648#64 7
  have alive : saved.ms = none := by rw [savedEq, init.1]; exact live
  have atPC : saved.rip = s.rip + 17#64 := by rw [savedEq, init.2.1]; rfl
  have regs : saved.regs = s.regs.set .rsp (callerStack s 648#64) := by rw [savedEq, init.2.2.1]
  have count : saved.regs.get .rdx = s.regs.get .rdx := by rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
  unfold counted
  rw [countLoad_effect _ alive, count]
  have unchanged : saved.mem.readSize .q (s.regs.get .rdx) = s.mem.readSize .q (s.regs.get .rdx) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    have preserved : saved.mem.read (s.regs.get .rdx + BitVec.ofNat 64 j.val) =
        s.mem.read (s.regs.get .rdx + BitVec.ofNat 64 j.val) := by
      rw [savedEq, init.2.2.2]
      apply pushedOutside
      rw [callerSavedBase]
      exact Crypto.SHA512OneShot.frameOffset _ _ 648 696 48 (by decide) (by decide) (countAway j)
    simp [byteView, Arm64.Memory.ofFn, preserved]
  change {saved with regs := saved.regs.set .rdx (saved.mem.readSize .q (s.regs.get .rdx)), rip := _} = _
  rw [unchanged]

set_option maxRecDepth 8192 in
theorem compressorStart (s : Cpu) (blocks : List Block) (ready : CompressorEntry s blocks) :
    CompressorStart s (start blocks.length s) blocks := by
  let saved := blockSaved s
  let passed := gated s
  have savedEq : saved = enteredCaller s 648#64 7 := caller_enter_execution s _ _ ready.live
  have init := entered_caller_state s 648#64 7
  have atPC : saved.rip = s.rip + 17#64 := by rw [savedEq, init.2.1]; rfl
  have regs : saved.regs = s.regs.set .rsp (callerStack s 648#64) := by rw [savedEq, init.2.2.1]
  have loaded := counted_view s ready.live ready.countAway
  have countedLive : (counted s).ms = none := by
    rw [loaded]
    change saved.ms = none
    rw [savedEq, init.1]
    exact ready.live
  have countedWord : (counted s).regs.get .rdx = s.mem.readSize .q (s.regs.get .rdx) := by
    rw [loaded]
    change (saved.regs.set .rdx _).get .rdx = _
    simp only [Regs.get_set_same]
  have branch := Crypto.SHA512OneShot.X86_64.blockGate_effect (counted s) countedLive (fun zero => by
    rw [loaded, show (blockSaved s).rip = _ from atPC, BitVec.add_assoc, BitVec.add_assoc]
    exact ready.skip (countedWord.symm.trans zero))
  have current : passed.regs = (s.regs.set .rsp (callerStack s 648#64)).set .rdx
      (s.mem.readSize .q (s.regs.get .rdx)) := by
    rw [show passed.regs = _ from branch.registers, loaded]
    change (saved.regs.set .rdx _) = _
    exact congrArg (fun r : Regs => r.set .rdx (s.mem.readSize .q (s.regs.get .rdx))) regs
  have memory : passed.mem = pushedMemory s 6 := by
    rw [show passed.mem = _ from branch.memory, loaded]
    exact (congrArg Cpu.mem savedEq).trans init.2.2.2
  have sp : passed.regs.get .rsp = callerStack s 648#64 := by rw [current, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same]
  have hash : hashAddress passed = hashAddress s := by unfold hashAddress; rw [current, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
  have source : passed.regs.get .rsi = s.regs.get .rsi := by
    rw [current, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
  have passedPC : passed.rip = s.rip + (if s.mem.readSize .q (s.regs.get .rdx) = 0#64 then 1115#64 else 29#64) := by
    have pc : (counted s).rip = s.rip + 20#64 := by rw [loaded, show (blockSaved s).rip = _ from atPC, BitVec.add_assoc]; rfl
    rw [show passed.rip = _ from branch.cursor, pc, countedWord]
    split <;> rw [BitVec.add_assoc] <;> rfl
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
    have pc : passed.rip = s.rip + (if ([] : List Block) = [] then 1115#64 else 37#64) := by
      rw [passedPC, ready.value]
      rfl
    exact ⟨sp, hash, source, pc, branch.live, fun h => False.elim (h rfl), keep, stored⟩
  · have nonzero : blocks.length ≠ 0 := fun n => empty (List.length_eq_zero_iff.mp n)
    rw [start, if_neg nonzero]
    have effect := spill_effect passed branch.live
    have word : passed.regs.get .rdx = BitVec.ofNat 64 blocks.length := by
      rw [current, Regs.get_set_same]
      exact ready.value
    have active : s.mem.readSize .q (s.regs.get .rdx) ≠ 0#64 := by
      intro zero
      have value := congrArg BitVec.toNat (ready.value.symm.trans zero)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ready.fits] at value
      exact nonzero value
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [effect]; exact sp
    · rw [effect]; exact hash
    · rw [effect]; exact source
    · rw [effect, passedPC, if_neg active, if_neg empty, BitVec.add_assoc]; rfl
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
  outsideAtZero : blocks = [] → ∀ p, 696 ≤ (p - callerStack s 648#64).toNat →
    out.mem.read p = s.mem.read p
  live : out.ms = none
  status : out.regs.get .rax = 0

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
    CompressorResult s (returned blocks.length s) blocks := by
  let entryState := start blocks.length s
  let finish := computed blocks.length s
  have entry := compressorStart s blocks ready.toCompressorEntry
  have body : BlockLoopFrame entryState finish ∧ inputHash finish =
      blocks.foldl (fun h block => compress block h) (inputHash entryState) := by
    by_cases empty : blocks = []
    · subst blocks
      exact ⟨⟨rfl, rfl, entry.live, fun _ _ _ => rfl⟩, rfl⟩
    · exact ⟨runBlocks_frame blocks entryState ready.ready entry.live (entry.count empty),
        runBlocks_hash blocks entryState ready.ready entry.live (entry.count empty)⟩
  have stack : finish.regs.get .rsp = callerStack s 648#64 := body.1.stack.trans entry.stack
  have context : hashAddress finish = hashAddress s := body.1.context.trans entry.context
  have before : inputHash entryState = inputHash s := by
    apply stateWords_injective
    apply Vector.ext
    intro k fits
    let i : Fin 8 := ⟨k, fits⟩
    change (inputHash entryState).words.get i = (inputHash s).words.get i
    rw [addressSource, addressSource, show hashAddress entryState = _ from entry.context, byteView_read64, byteView_read64]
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
    have last := body.1.outside p (by rw [show entryState.regs.get .rsp = _ from entry.stack]; exact (by decide : 648 ≤ 696).trans early)
      (by rw [show hashAddress entryState = _ from entry.context]; exact ready.linkAway j)
    exact last.trans (byteCells (entry.outside p early))
  have saved (i : Fin 6) : finish.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
    rw [← entry.saved i, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply body.1.outside
    · rw [show entryState.regs.get .rsp = _ from entry.stack, callerSavedBase]
      exact nestedSlot _ i j
    · rw [show hashAddress entryState = _ from entry.context]
      exact ready.saveAway i j
  have linkBase : finish.regs.get .rsp + 648#64 + 48#64 = s.regs.get .rsp := by
    rw [stack, ← callerSavedBase, savedBase, BitVec.sub_add_cancel]
  have canonicalReturn : canonical (finish.mem.readSize .q (finish.regs.get .rsp + 648#64 + 48#64)) = true := by
    rw [linkBase, word]
    exact ready.returnCanonical
  let readyReturn := positioned blocks.length s
  have status := statusWrite_effect finish body.1.live
  have retSP : readyReturn.regs.get .rsp = finish.regs.get .rsp := status.2.2.1
  have retMemory : readyReturn.mem = finish.mem := status.2.1
  have boundReturn : canonical (readyReturn.mem.readSize .q (readyReturn.regs.get .rsp + 648#64 + 48#64)) = true := by
    rw [retMemory, retSP]
    exact canonicalReturn
  have pop : returned blocks.length s = restoredState readyReturn 648#64 7 :=
    caller_leave_execution readyReturn 648#64 7 status.2.2.2 boundReturn
  have exit := restored_stack_and_link readyReturn 648#64 7
  rw [pop]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (restored_live _ _ _).trans status.2.2.2, (restored_status _ _ _).trans status.1⟩
  · rw [exit.1, retSP, BitVec.add_assoc, show 56#64 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, ← BitVec.add_assoc, linkBase]
  · rw [exit.2.1, retMemory, retSP, linkBase, word]
  · intro i
    rw [restored_register, retMemory, retSP, stack, ← callerSavedBase]
    exact saved i
  · intro i
    rw [exit.2.2, retMemory, ← context, ← addressSource, body.2, before]
  · intro p away hashAway
    rw [exit.2.2, retMemory]
    have keep := body.1.outside p
      (by rw [show entryState.regs.get .rsp = _ from entry.stack]; exact (by decide : 648 ≤ 696).trans away)
      (by rw [show hashAddress entryState = _ from entry.context]; exact hashAway)
    exact (read8_of_cell p keep).trans (entry.outside p away)
  · intro zero p away
    rw [exit.2.2, retMemory]
    have same : finish = entryState := by
      change computed blocks.length s = start blocks.length s
      simp only [zero, List.length_nil, computed, Crypto.SHA512OneShot.X86_64.runBlocks_zero]
    rw [same]
    exact entry.outside p away

end Crypto.SHA512Blocks.X86_64
