import Proofs.SHA512Block.ARM64CompressionRegisters

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (routineImage decodeAt)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Reference.SHA512Block (compress)

def blockEntry : List Arm64.Instr :=
  [.addSubImm .W64 .SUB .sp .sp 640#12 false, .cbz .W64 false .x2 912#64,
    .addSubImm .W64 .ADD .x4 .sp 0#12 false, .moveWide .W64 .MOVZ .x15 16#16 0]

def blockReturn : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x2 .x2 1#12 false, .bCond .NE (-904#64),
    .addSubImm .W64 .ADD .sp .sp 640#12 false, .ret .lr]

def blockEntryImage := Crypto.SHA512SeedImage.ARM64.blocks.take 4
def blockReturnImage := Crypto.SHA512SeedImage.ARM64.blocks.drop 227

theorem oneBlockBoundaries_decoded :
    [0, 4, 8, 12].mapM (decodeAt (routineImage blockEntryImage)) = some blockEntry ∧
      [0, 4, 8, 12].mapM (decodeAt (routineImage blockReturnImage)) = some blockReturn := by decide +kernel

def oneBlockEntry (s : Arm64.State) := runDecoded blockEntry s
def oneBlockReturn (s : Arm64.State) := runDecoded blockReturn (compressorDigest (oneBlockEntry s))

structure OneBlockEntryView (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 16#64
  stack : out.sp = s.sp - 640#64
  source : out.readReg64 .x1 = s.readReg64 .x1
  hash : hashAddress out = hashAddress s
  count : out.readReg64 .x2 = 1#64
  inputCount : out.readReg64 .x15 = 16#64
  scheduleBase : out.readReg64 .x4 = out.sp
  status : out.status = s.status

private def allocatedBlock (s : Arm64.State) : Arm64.State :=
  {s with sp := s.sp - 640#64, pc := s.pc + 4#64}

set_option maxHeartbeats 1500000 in
private theorem allocation_effect (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUB .sp .sp 640#12 false) s =
      allocatedBlock s := by
  have amount := addWithCarry64_sub s.sp 640#64
  have complement : (~~~640#64) = 18446744073709550975#64 := rfl
  rw [complement] at amount
  let next : Arm64.State := {
    s with
    sp := (Arm64.AddWithCarry64 s.sp 18446744073709550975#64 true).1
    pc := s.pc + 4#64 }
  change next = allocatedBlock s
  unfold next
  rw [amount]
  rfl

private theorem blockGate_effect (s : Arm64.State) (one : s.readReg64 .x2 = 1#64) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.cbz .W64 false .x2 912#64) (allocatedBlock s) =
      (allocatedBlock s).advancePC := by
  have blocks : s.regs.regs 2#5 = 1#64 := one
  simp (config := {decide := true}) [allocatedBlock, Arm64.execInstWithSvc, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.RegFile.read, blocks]

theorem oneBlockGate_effect (s : Arm64.State) (one : s.readReg64 .x2 = 1#64) :
    let mid := runDecoded (blockEntry.take 2) s
    mid.pc = s.pc + 8#64 ∧ mid.status = s.status := by
  have route : runDecoded (blockEntry.take 2) s =
      Arm64.execInstWithSvc Arm64.noSyscalls (.cbz .W64 false .x2 912#64)
        (Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUB .sp .sp 640#12 false) s) := rfl
  rw [route, allocation_effect, blockGate_effect s one]
  constructor
  · change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rfl

private theorem blockSetup_effect (s : Arm64.State) :
    runDecoded (blockEntry.drop 2) s =
      ((s.writeReg64 .x4 s.sp).writeReg64 .x15 16#64).setPC (s.pc + 8#64) := by
  simp (config := {decide := true}) [blockEntry, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.execMoveWide, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

theorem oneBlockEntry_effect (s : Arm64.State) (one : s.readReg64 .x2 = 1#64) :
    OneBlockEntryView s (oneBlockEntry s) := by
  have route : oneBlockEntry s = runDecoded (blockEntry.drop 2)
      (Arm64.execInstWithSvc Arm64.noSyscalls (.cbz .W64 false .x2 912#64)
        (Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUB .sp .sp 640#12 false) s)) := rfl
  rw [route, allocation_effect, blockGate_effect s one, blockSetup_effect]
  refine ⟨rfl, ?_, rfl, rfl, rfl, one, rfl, rfl, rfl⟩
  change s.pc + 4#64 + 4#64 + 8#64 = _
  rw [BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
  rfl

structure OneBlockExitView (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem
  pc : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp + 640#64
  remaining : out.readReg64 .x2 = 0#64
  status : out.status = s.status

set_option maxHeartbeats 2000000 in
theorem oneBlockExit_effect (s : Arm64.State) (one : s.readReg64 .x2 = 1#64) :
    OneBlockExitView s (runDecoded blockReturn s) := by
  have count : s.regs.regs 2#5 = 1#64 := one
  have zero : (Arm64.AddWithCarry64 1#64 18446744073709551614#64 true).1 = 0#64 := by decide +kernel
  constructor <;>
    simp (config := {decide := true}) [blockReturn, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.setPState, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC, count, zero, addWithCarry64_add,
      BitVec.add_assoc]

structure OneBlockInput (s : Arm64.State) : Prop where
  one : s.readReg64 .x2 = 1#64
  prepared : CompressionInput (oneBlockEntry s)

structure OneBlockResult (s out : Arm64.State) : Prop where
  digest : ∀ i : Fin 8, out.mem.read64 (hashAddress s + wordOffset i.val) =
    (compress (initialBlock s) (inputHash s)).words.get i
  stack : out.sp = s.sp
  returns : out.pc = s.readReg64 .lr
  kept : RegisterFrame nativeSaved s out
  outside : ∀ p, 640 ≤ (p - (s.sp - 640#64)).toNat → 64 ≤ (p - hashAddress s).toNat →
    out.mem.cells p = s.mem.cells p

private theorem entryHash_same (s out : Arm64.State) (v : OneBlockEntryView s out) :
    inputHash out = inputHash s := by
  simp only [inputHash, digestWord, v.hash, v.memory]

private theorem entryBlock_same (s out : Arm64.State) (v : OneBlockEntryView s out) :
    initialBlock out = initialBlock s := by
  simp only [initialBlock, inputWords, v.memory, v.source]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem runOneBlock_result (s : Arm64.State) (inv : OneBlockInput s) :
    OneBlockResult s (oneBlockReturn s) := by
  let input := oneBlockEntry s
  let finished := compressorDigest input
  have entered : OneBlockEntryView s input := oneBlockEntry_effect s inv.one
  have ran : CompressorProgress input finished := compressorDigest_control input inv.prepared
  have exit : OneBlockExitView finished (oneBlockReturn s) :=
    oneBlockExit_effect finished (ran.blocks.trans entered.count)
  have entryKept : RegisterFrame nativeSaved s input := decoded_register_frame _ blockEntry _ (by decide +kernel)
  have allKept : RegisterFrame nativeSaved s finished := entryKept.trans (compressor_keeps input)
  have kept : RegisterFrame nativeSaved s (oneBlockReturn s) :=
    allKept.trans (decoded_register_frame _ blockReturn finished (by decide +kernel))
  refine ⟨?_, ?_, exit.pc.trans (allKept.regs 30#5 (by decide)), kept, ?_⟩
  · intro i
    have digest := compressorDigest_reference input inv.prepared i
    rw [entered.hash, entryHash_same s input entered, entryBlock_same s input entered] at digest
    rw [exit.memory]
    exact digest
  · rw [exit.stack, ran.stack, entered.stack, BitVec.sub_add_cancel]
  · intro p frame hash
    rw [exit.memory, ran.preserved p (by rw [entered.stack]; exact frame) (by rw [entered.hash]; exact hash),
      entered.memory]

end Crypto.SHA512Block.ARM64
