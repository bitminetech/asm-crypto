import Reference.SHA512Digest
import Proofs.SHA512OneShot.FrameOffsets
import Proofs.SHA512OneShot.X86BlockLoopControl
import Proofs.SHA512OneShot.X86BlockInputCursor
import Proofs.SHA512Block.X86OneBlockReplay

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta write64_cells_outside)
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Digest (stateWords_injective)
open Crypto.SHA512Block.X86_64

/-- The backward edge re-enters after the count spill, at XOR EBP, EBP. -/
def loopSetup : List Instr := blockSetupCode.drop 1
def preparedBlock (s : Cpu) := run loopSetup s
def runBlock (s : Cpu) := run blockLoopEndCode (compressorDigest (preparedBlock s))

private def repeatStep (step : Cpu → Cpu) : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s => repeatStep step n (step s)

private theorem repeatStep_zero (step : Cpu → Cpu) (s : Cpu) : repeatStep step 0 s = s := rfl

private theorem repeatStep_succ (step : Cpu → Cpu) (n : Nat) (s : Cpu) :
    repeatStep step (n + 1) s = repeatStep step n (step s) := rfl

abbrev runBlocks := repeatStep runBlock

theorem runBlocks_zero (s : Cpu) : runBlocks 0 s = s := repeatStep_zero runBlock s

theorem runBlocks_succ (n : Nat) (s : Cpu) : runBlocks (n + 1) s = runBlocks n (runBlock s) :=
  repeatStep_succ runBlock n s

structure BlockOperand (s : Cpu) (block : Block) : Prop where
  compressor : CompressionInput (preparedBlock s)
  bytes : initialBlock (preparedBlock s) = block
  countDisjoint : ∀ i : Fin 8,
    64 ≤ (frameCount (preparedBlock s) + BitVec.ofNat 64 i.val - hashAddress (preparedBlock s)).toNat
  outputDisjoint : ∀ i j : Fin 8,
    8 ≤ (digestWordAddress (preparedBlock s) i.val + BitVec.ofNat 64 j.val - frameCount (preparedBlock s)).toNat
  canonical : canonical s.rip = true

def LoopInputs : List Block → Cpu → Prop
  | [], _ => True
  | block :: rest, s => BlockOperand s block ∧ LoopInputs rest (runBlock s)

theorem setup_effect (s : Cpu) (live : s.ms = none) :
    preparedBlock s = {
      s with
      regs := s.regs.set .rbp 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 2#64 } := by
  change step ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ s = _
  rw [step_xor_reg_reg _ _ _ live]
  simp [Value.writeView, Value.trunc]

private theorem hashWord (s : Cpu) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.readSize .q (digestWordAddress s i.val) := by
  fin_cases i <;> rfl

private theorem count_frame (s : Cpu) (i : Fin 8) :
    640 ≤ (frameCount s + BitVec.ofNat 64 i.val - s.regs.get .rsp).toNat := by
  unfold frameCount
  rw [BitVec.add_assoc, BitVec.add_comm (s.regs.get .rsp), BitVec.add_sub_cancel, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  omega

structure BlockResult (s out : Cpu) (block : Block) (remaining : Val) : Prop where
  digest : inputHash out = compress block (inputHash s)
  count : out.mem.readSize .q (frameCount out) = remaining
  live : out.ms = none
  cursor : out.rip = s.rip + (if remaining = 0#64 then 1078#64 else 0#64)
  stack : out.regs.get .rsp = s.regs.get .rsp
  source : out.regs.get .rsi = s.regs.get .rsi + 128#64
  context : hashAddress out = hashAddress s
  outside : ∀ p : Val, 648 ≤ (p - s.regs.get .rsp).toNat → 64 ≤ (p - hashAddress s).toNat →
    (byteView out.mem).cells p = (byteView s.mem).cells p

set_option maxRecDepth 8192 in
private theorem finishBlock (s setup finished out : Cpu) (block : Block) (remaining : Val)
    (head : setup = {
      s with
      regs := s.regs.set .rbp 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 2#64 })
    (progress : X86CompressorProgress setup finished)
    (branch : LatchView finished out remaining)
    (before : inputHash setup = inputHash s)
    (sourceHeld : finished.regs.get .rsi = setup.regs.get .rsi)
    (outputDisjoint : ∀ i j : Fin 8,
      8 ≤ (digestWordAddress setup i.val + BitVec.ofNat 64 j.val - frameCount setup).toNat)
    (digestWords : ∀ i : Fin 8, finished.mem.readSize .q (digestWordAddress setup i.val) =
      (compress block (inputHash setup)).words.get i) :
    BlockResult s out block remaining := by
  have outputAddress (i : Nat) : digestWordAddress out i = digestWordAddress setup i := by
    unfold digestWordAddress hashAddress
    rw [show out.regs = _ from branch.registers]
    simp [Regs.get_set_ne]
    exact progress.hash
  have slot : frameCount finished = frameCount setup := by
    unfold frameCount
    rw [progress.stack]
  have sp : setup.regs.get .rsp = s.regs.get .rsp := by
    rw [show setup = _ from head]
    simp [Regs.get_set_ne]
  have src : setup.regs.get .rsi = s.regs.get .rsi := by
    rw [show setup = _ from head]
    simp [Regs.get_set_ne]
  refine ⟨?_, ?_, branch.live, ?_, branch.stack.trans (progress.stack.trans sp),
    ?_, ?_, ?_⟩
  · apply stateWords_injective
    apply Vector.ext
    intro i inside
    change (inputHash out).words.get ⟨i, inside⟩ = (compress block (inputHash s)).words.get ⟨i, inside⟩
    rw [hashWord, outputAddress, ← before, ← digestWords]
    rw [show out.mem = _ from branch.memory, byteView_read64, byteView_read64, byteView_write64]
    apply read64_eq_of_cells
    intro j
    apply write64_cells_outside
    rw [show finished.regs.get .rsp + 640#64 = frameCount finished from rfl, slot]
    exact outputDisjoint ⟨i, inside⟩ j
  · rw [show out.mem = _ from branch.memory]
    have held : frameCount out = frameCount finished := by
      unfold frameCount
      rw [show out.regs.get .rsp = _ from branch.stack]
    rw [held, ← show frameCount finished = finished.regs.get .rsp + 640#64 from rfl, read64_write64]
  · rw [show out.rip = _ from branch.cursor, progress.pc,
      show setup.rip = s.rip + 2#64 from congrArg Cpu.rip head]
    split <;> simp [BitVec.add_assoc]
  · rw [show out.regs = _ from branch.registers, Regs.get_set_same,
      sourceHeld, src]
  · have same := outputAddress 0
    simpa [digestWordAddress, head, hashAddress, Regs.get_set_ne] using same
  · intro address frame hash
    have source : hashAddress setup = hashAddress s := by
      rw [show setup = _ from head]
      simp [hashAddress, Regs.get_set_ne]
    have safe : 8 ≤ (address - (finished.regs.get .rsp + 640#64)).toNat := by
      rw [progress.stack, sp]
      exact Crypto.SHA512OneShot.frameOffset _ _ 640 648 8 (by decide) (by decide) frame
    rw [show out.mem = _ from branch.memory, byteView_write64, write64_cells_outside _ _ _ _ safe,
      progress.outside _ (by rw [sp]; exact (by decide : 640 ≤ 648).trans frame) (by rw [source]; exact hash),
      show setup.mem = s.mem by rw [show setup = _ from head]]

private theorem latchAfterCompressor (s setup finished : Cpu) (remaining : Val)
    (progress : X86CompressorProgress setup finished)
    (setupPC : setup.rip = s.rip + 2#64)
    (setupCount : setup.mem.readSize .q (frameCount setup) = remaining + 1#64)
    (separate : ∀ i : Fin 8,
      64 ≤ (frameCount setup + BitVec.ofNat 64 i.val - hashAddress setup).toNat)
    (canonicalPC : canonical s.rip = true) :
    LatchView finished (run blockLoopEndCode finished) remaining := by
  have slot : frameCount finished = frameCount setup := by
    unfold frameCount
    rw [progress.stack]
  have pc : finished.rip + (-1060#64) = s.rip := by
    rw [progress.pc, setupPC]
    simp [BitVec.add_assoc]
  have stored : finished.mem.readSize .q (frameCount finished) = remaining + 1#64 := by
    rw [slot, ← setupCount, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro i
    exact progress.outside _ (count_frame setup i) (separate i)
  have back : remaining ≠ 0#64 → canonical (finished.rip + (-1060#64)) = true := by
    intro _
    rw [pc]
    exact canonicalPC
  exact blockLatch_effect finished remaining progress.live stored back

private theorem compressorWordBlock (setup finished : Cpu) (block : Block)
    (same : initialBlock setup = block)
    (ready : ∀ i : Fin 8, finished.mem.readSize .q (digestWordAddress setup i.val) =
      (compress (initialBlock setup) (inputHash setup)).words.get i) (i : Fin 8) :
    finished.mem.readSize .q (digestWordAddress setup i.val) = (compress block (inputHash setup)).words.get i :=
  (ready i).trans (congrArg (fun b => (compress b (inputHash setup)).words.get i) same)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem runBlock_hash (s : Cpu) (block : Block) (ready : BlockOperand s block) (remaining : Val)
    (live : s.ms = none) (count : s.mem.readSize .q (frameCount s) = remaining + 1#64) :
    BlockResult s (runBlock s) block remaining := by
  let setup := preparedBlock s
  let finished := compressorDigest setup
  have head := setup_effect s live
  have progress := compressorDigest_progress setup ready.compressor
  have setupCount : setup.mem.readSize .q (frameCount setup) = remaining + 1#64 := by
    simpa [setup, head, frameCount, Regs.get_set_ne] using count
  have branch := latchAfterCompressor s setup finished remaining progress (congrArg Cpu.rip head)
    setupCount ready.countDisjoint ready.canonical
  have before : inputHash setup = inputHash s := by
    simp [setup, head, inputHash, digestWordAddress, hashAddress, Regs.get_set_ne]
  exact finishBlock s setup finished (runBlock s) block remaining head progress branch before
    (body_keeps_source setup ready.compressor) ready.outputDisjoint
    (compressorWordBlock setup finished block ready.bytes (compressorDigest_reference setup ready.compressor))

set_option maxRecDepth 8192 in
theorem runBlocks_hash (blocks : List Block) (s : Cpu) (ready : LoopInputs blocks s) (live : s.ms = none)
    (count : s.mem.readSize .q (frameCount s) = BitVec.ofNat 64 blocks.length) :
    inputHash (runBlocks blocks.length s) =
      blocks.foldl (fun digest block => compress block digest) (inputHash s) := by
  induction blocks generalizing s with
  | nil => rw [List.length_nil, runBlocks_zero, List.foldl_nil]
  | cons block rest ih =>
    obtain ⟨first, tail⟩ := ready
    have counter : s.mem.readSize .q (frameCount s) = BitVec.ofNat 64 rest.length + 1#64 := by
      simpa only [List.length_cons, BitVec.ofNat_add] using count
    have step := runBlock_hash s block first (BitVec.ofNat 64 rest.length) live counter
    rw [List.length_cons, runBlocks_succ]
    simp only [List.foldl_cons, ih _ tail step.live step.count, step.digest]

structure BlockLoopFrame (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp
  context : hashAddress out = hashAddress s
  live : out.ms = none
  outside : ∀ p : Val, 648 ≤ (p - s.regs.get .rsp).toNat → 64 ≤ (p - hashAddress s).toNat →
    (byteView out.mem).cells p = (byteView s.mem).cells p

set_option maxRecDepth 8192 in
theorem runBlocks_frame (blocks : List Block) (s : Cpu) (ready : LoopInputs blocks s) (live : s.ms = none)
    (count : s.mem.readSize .q (frameCount s) = BitVec.ofNat 64 blocks.length) :
    BlockLoopFrame s (runBlocks blocks.length s) := by
  induction blocks generalizing s with
  | nil =>
    rw [List.length_nil, runBlocks_zero]
    exact ⟨rfl, rfl, live, fun _ _ _ => rfl⟩
  | cons block rest ih =>
    obtain ⟨first, tail⟩ := ready
    have counter : s.mem.readSize .q (frameCount s) = BitVec.ofNat 64 rest.length + 1#64 := by
      simpa only [List.length_cons, BitVec.ofNat_add] using count
    have step := runBlock_hash s block first (BitVec.ofNat 64 rest.length) live counter
    have next := ih _ tail step.live step.count
    rw [List.length_cons, runBlocks_succ]
    refine ⟨next.stack.trans step.stack, next.context.trans step.context, next.live, ?_⟩
    intro p apart hash
    exact (next.outside p (by rw [step.stack]; exact apart) (by rw [step.context]; exact hash)).trans
      (step.outside p apart hash)

end Crypto.SHA512OneShot.X86_64
