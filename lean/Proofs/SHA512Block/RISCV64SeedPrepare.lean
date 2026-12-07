import Proofs.SHA512Block.RISCV64SeedPadding
import Proofs.SHA512Block.RISCV64SeedLengthFrame

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (address_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.SHA512Block (paddedSeed)

def seedFinalEndZero (s : CPU) := seedPadGuard.step (afterSeedZeroPad s)
def seedFinalChooseLength (s : CPU) := execute seedFinalChooseBlock (seedFinalEndZero s)
def seedFinalLengthStart (s : CPU) := lengthRun lengthSetup (seedFinalChooseLength s)
def seedFinalLengthLittle (s : CPU) := runLengthStores (seedFinalLengthStart s) 8
def seedFinalReverseStart (s : CPU) := execute lengthReverseSetup (seedFinalLengthLittle s)
def seedFinalPrepared (s : CPU) := runLengthReverse (seedFinalReverseStart s) 4

def SeedPrefixAvailable (s : CPU) (seed : Vector UInt8 32) : Prop :=
  ∀ i : Fin 32, s.mem.read8 (seedBuffer s + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec

structure PreparedSeed (s out : CPU) (seed : Vector UInt8 32) (advance : Addr := 194#64) : Prop where
  bytes : ∀ i : Fin 128, out.mem.read8 (seedBuffer s + BitVec.ofNat 64 i.val) = (paddedSeed seed)[i.val].toBitVec
  unchanged : ∀ p, 128 ≤ (p - seedBuffer s).toNat → out.mem.cells p = s.mem.cells p
  pc : out.pc = s.pc + advance
  context : out.reg 8#5 = s.reg 10#5
  output : out.reg 9#5 = s.reg 11#5
  buffer : out.reg 18#5 = seedBuffer s
  stack : out.reg 2#5 = s.reg 2#5

private theorem cancel_context (a b c d : Addr) : a + b + c - (a + d) = b + c - d := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    a + b + c = (b + c) + a := by ac_rfl
    _ = ((b + c - d) + d) + a := by rw [BitVec.sub_add_cancel]
    _ = (b + c - d) + (a + d) := by ac_rfl

private theorem contextCount_kept (s out : CPU) (seed : Vector UInt8 32)
    (ready : SeedZeroPadded s out seed) :
    out.mem.read64 (s.reg 10#5 + 64#64) = s.mem.read64 (s.reg 10#5 + 64#64) := by
  apply read64_eq_of_cells
  intro j
  apply ready.frame
  apply Or.inr
  rw [seedBuffer, cancel_context]
  have finite : ∀ i : Fin 8, 128 ≤ (64#64 + BitVec.ofNat 64 i.val - 72#64).toNat := by decide +kernel
  exact finite j

private theorem outsideLengthFrame (addr base : Addr) (out : 128 ≤ (addr - base).toNat) :
    16 ≤ (addr - (base + 112#64)).toNat := by
  rw [← BitVec.sub_sub]
  let distance := addr - base
  change 16 ≤ (distance - 112#64).toNat
  have valid : 112#64 ≤ distance := by rw [BitVec.le_def]; exact (by decide : 112 ≤ 128).trans out
  rw [BitVec.toNat_sub_of_le valid]
  change 16 ≤ distance.toNat - 112
  change 128 ≤ distance.toNat at out
  omega

private theorem lengthMemory_outside (s : CPU) (p : Addr) (outside : 16 ≤ (p - s.reg 28#5).toNat) :
    (memoryWithLength s).cells p = s.mem.cells p :=
  (reverseSeedLength_outside _ _ _ 4 (by decide) outside).trans
    (littleSeedLength_outside s 8 (by decide) p outside)

private structure SeedPhaseFacts (s zero gate branch initialized little setup out : CPU)
    (seed : Vector UInt8 32) (choiceAdvance : Addr) : Prop where
  zeros : SeedZeroPadded s zero seed
  gateStep : gate = zero.advance 16
  chosen : branch.pc = gate.pc + choiceAdvance ∧ branch.mem = gate.mem ∧
    branch.reg 8#5 = gate.reg 8#5 ∧ branch.reg 9#5 = gate.reg 9#5 ∧
    branch.reg 18#5 = gate.reg 18#5 ∧ branch.reg 2#5 = gate.reg 2#5
  start : LengthSetupView branch initialized
  wrote : LengthLoopView initialized little 8
  reverse : setup.reg 7#5 = 0#64 ∧ setup.reg 28#5 = little.reg 18#5 + 112#64 ∧
    setup.mem = little.mem ∧ setup.pc = little.pc + 6#64 ∧
    ∀ r, SeedFrameRegister r → setup.reg r = little.reg r
  final : SeedLengthReverseView setup out 4
  finalRegs : ∀ r, SeedFrameRegister r → out.reg r = setup.reg r

private theorem assemblePrepared {s zero gate branch initialized little setup out : CPU}
    {seed : Vector UInt8 32} {choiceAdvance : Addr}
    (facts : SeedPhaseFacts s zero gate branch initialized little setup out seed choiceAdvance) :
    PreparedSeed s out seed (148#64 + choiceAdvance) := by
  let zeros := facts.zeros
  have gateShape := facts.gateStep
  have short := facts.chosen
  let len := facts.start
  let wrote := facts.wrote
  have reverse := facts.reverse
  let endView := facts.final
  have gateHash : gate.reg 8#5 = s.reg 10#5 := by rw [gateShape, Crypto.RISCV64.reg_advance]; exact zeros.context
  have gateOutput : gate.reg 9#5 = s.reg 11#5 := by rw [gateShape, Crypto.RISCV64.reg_advance]; exact zeros.output
  have gateBuffer : gate.reg 18#5 = seedBuffer s := by rw [gateShape, Crypto.RISCV64.reg_advance]; exact zeros.buffer
  have gateStack : gate.reg 2#5 = s.reg 2#5 := by rw [gateShape, Crypto.RISCV64.reg_advance]; exact zeros.stack
  have gateMem : gate.mem = zero.mem := by rw [gateShape]; rfl
  have chosenBuffer : branch.reg 18#5 = seedBuffer s := short.2.2.2.2.1.trans gateBuffer
  have startLength : initialized.reg 28#5 = seedBuffer s + 112#64 :=
    len.pointer.trans (congrArg (· + 112#64) chosenBuffer)
  have place : setup.reg 28#5 = initialized.reg 28#5 :=
    (reverse.2.1.trans (congrArg (· + 112#64) (wrote.buffer.trans len.buffer))).trans len.pointer.symm
  have snapshot : initialized.mem = zero.mem := len.memory.trans (short.2.1.trans gateMem)
  have memory : out.mem = memoryWithLength initialized := by
    rw [show out.mem = _ from endView.memory, show setup.mem = _ from reverse.2.2.1,
      show little.mem = _ from wrote.memory, place]
    rfl
  have seen (r : Crypto.RISCV64.Reg) (h : SeedFrameRegister r) :
      out.reg r = little.reg r :=
    (facts.finalRegs r h).trans (reverse.2.2.2.2 r h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [memory]
    exact seedPadding_memory initialized seed (seedBuffer s) startLength
      (fun j => (congrArg (fun m : Arm64.Memory => m.read8 _) snapshot).trans (zeros.bytes j)) i
  · intro p away
    rw [memory]
    have preserved := lengthMemory_outside initialized p (by rw [startLength]; exact outsideLengthFrame _ _ away)
    rw [preserved, snapshot]
    exact zeros.frame p (.inr away)
  · have zPC : zero.pc = s.pc + 34#64 := zeros.pc
    have gPC : gate.pc = zero.pc + 16#64 := by rw [gateShape]; rfl
    have bPC : branch.pc = gate.pc + choiceAdvance := short.1
    have iPC : initialized.pc = branch.pc + 16#64 := len.pc
    have lPC : little.pc = initialized.pc + 24#64 := wrote.pc
    have sPC : setup.pc = little.pc + 6#64 := reverse.2.2.2.1
    have endPC : out.pc = setup.pc + 52#64 := endView.pc
    rw [endPC, sPC, lPC, iPC, bPC, gPC, zPC]
    bv_omega
  · exact (seen 8#5 (.inl rfl)).trans (wrote.context.trans (len.context.trans (short.2.2.1.trans gateHash)))
  · exact (seen 9#5 (.inr (.inl rfl))).trans (wrote.output.trans
      (len.output.trans (short.2.2.2.1.trans gateOutput)))
  · exact (seen 18#5 (.inr (.inr (.inl rfl)))).trans (wrote.buffer.trans (len.buffer.trans chosenBuffer))
  · exact (seen 2#5 (.inr (.inr (.inr rfl)))).trans (wrote.stack.trans
      (len.stack.trans (short.2.2.2.2.2.trans gateStack)))

attribute [local irreducible] runSeedZeroPad runLengthStores runLengthReverse execute lengthRun
attribute [local irreducible] seedPadGuard

private theorem finalZeroGate (s : CPU) (seed : Vector UInt8 32)
    (zeros : SeedZeroPadded s (afterSeedZeroPad s) seed) :
    seedFinalEndZero s = (afterSeedZeroPad s).advance 16 :=
  seedPadGuard_done _ zeros.index zeros.limit

private theorem finalZeroCount (s zero gate : CPU) (seed : Vector UInt8 32)
    (count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64)
    (zeros : SeedZeroPadded s zero seed) (gateShape : gate = zero.advance 16) :
    gate.mem.read64 (gate.reg 8#5 + 64#64) = 32#64 := by
  rw [gateShape, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_advance, zeros.context,
    contextCount_kept s zero seed zeros, count]

theorem finalChooseView (s : CPU) (seed : Vector UInt8 32)
    (count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64)
    (zeros : SeedZeroPadded s (afterSeedZeroPad s) seed) :
    let gate := seedFinalEndZero s
    let branch := seedFinalChooseLength s
    (branch.pc = gate.pc + 46#64 ∧ branch.mem = gate.mem ∧
    branch.reg 8#5 = gate.reg 8#5 ∧ branch.reg 9#5 = gate.reg 9#5 ∧
    branch.reg 18#5 = gate.reg 18#5 ∧ branch.reg 2#5 = gate.reg 2#5) ∧
      branch.mem.read64 (branch.reg 8#5 + 64#64) = 32#64 := by
  let gate := seedFinalEndZero s
  let branch := seedFinalChooseLength s
  have gateCount := finalZeroCount s (afterSeedZeroPad s) gate seed count zeros (finalZeroGate s seed zeros)
  have short := seedFinalChooseBlock_effect gate gateCount
  refine ⟨short, ?_⟩
  change branch.mem.read64 (branch.reg 8#5 + 64#64) = 32#64
  rw [show branch.mem = _ from short.2.1, show branch.reg 8#5 = _ from short.2.2.1]
  exact gateCount

private theorem finalLengthStores (s : CPU) (len : LengthSetupView (seedFinalChooseLength s) (seedFinalLengthStart s)) :
    LengthLoopView (seedFinalLengthStart s) (seedFinalLengthLittle s) 8 :=
  runLengthStores_effect (seedFinalLengthStart s) len.upper len.lower len.index 8 (by decide)

private theorem finalReverse (s : CPU) :
    SeedLengthReverseView (seedFinalReverseStart s) (seedFinalPrepared s) 4 :=
  lengthReverse_effect (seedFinalReverseStart s) (reverseSetup_view (seedFinalLengthLittle s)).1 4 (by decide)

private theorem finalPreserved (s : CPU) (r : Crypto.RISCV64.Reg) (h : SeedFrameRegister r) :
    (seedFinalPrepared s).reg r = (seedFinalReverseStart s).reg r :=
  reverseLength_keeps (seedFinalReverseStart s) 4 r h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedFinalPrepared_effect (s : CPU) (seed : Vector UInt8 32)
    (count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (copied : SeedPrefixAvailable s seed) :
    PreparedSeed s (seedFinalPrepared s) seed := by
  have zeros := zeroPad_exact s seed count copied
  have choice := finalChooseView s seed count zeros
  have setup := lengthSetup_effect (seedFinalChooseLength s) choice.2
  exact assemblePrepared (⟨zeros, finalZeroGate s seed zeros, choice.1, setup, finalLengthStores s setup,
    reverseSetup_view (seedFinalLengthLittle s), finalReverse s, finalPreserved s⟩ :
      SeedPhaseFacts s (afterSeedZeroPad s) (seedFinalEndZero s) (seedFinalChooseLength s)
        (seedFinalLengthStart s) (seedFinalLengthLittle s) (seedFinalReverseStart s) (seedFinalPrepared s) seed 46#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedFinalPrepared_effect_at (s : CPU) (seed : Vector UInt8 32)
    (count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (copied : SeedPrefixAvailable s seed)
    (delta : Addr) :
    let branch := execute (seedFinalChooseBlockAt delta) (seedFinalEndZero s)
    let opened := lengthRun lengthSetup branch
    let written := runLengthStores opened 8
    let setup := execute lengthReverseSetup written
    PreparedSeed s (runLengthReverse setup 4) seed (160#64 + delta) := by
  let zero := afterSeedZeroPad s
  let gate := seedFinalEndZero s
  let branch := execute (seedFinalChooseBlockAt delta) gate
  let opened := lengthRun lengthSetup branch
  let written := runLengthStores opened 8
  let setup := execute lengthReverseSetup written
  have zeros := zeroPad_exact s seed count copied
  have gateShape := finalZeroGate s seed zeros
  have gateCount := finalZeroCount s zero gate seed count zeros gateShape
  have choice := seedFinalChooseBlock_effect_at gate gateCount delta
  have branchCount : branch.mem.read64 (branch.reg 8#5 + 64#64) = 32#64 := by
    rw [show branch.mem = _ from choice.2.1, show branch.reg 8#5 = _ from choice.2.2.1]
    exact gateCount
  have len := lengthSetup_effect branch branchCount
  have write := runLengthStores_effect opened len.upper len.lower len.index 8 (by decide)
  have reverse := reverseSetup_view written
  have shifted := lengthReverse_effect setup reverse.1 4 (by decide)
  have facts : SeedPhaseFacts s zero gate branch opened written setup (runLengthReverse setup 4) seed (12#64 + delta) :=
    ⟨zeros, gateShape, choice, len, write, reverse, shifted, fun r h => reverseLength_keeps setup 4 r h⟩
  have offset : 148#64 + (12#64 + delta) = 160#64 + delta := by bv_omega
  exact offset ▸ assemblePrepared facts

end Crypto.SHA512Block.RISCV64
