import Proofs.Ed25519PublicKey.ARM64LinkedGrantsCore
import Reference.SHA512Final
import Proofs.SHA512Blocks.ARM64FinalPreparation
import Proofs.ARM64.ImportedCallerEntry
import Proofs.Ed25519PublicKey.ARM64AddressGeometry

namespace Crypto.SHA512Final.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_write)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath subAligned)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_outside)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot.ARM64 (PadInput)

def stateRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 200⟩
def digestRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 64⟩
def stackRegion (s : Arm64.State) : Region := ⟨s.sp - 736#64, 736⟩
def savedRegion (s : Arm64.State) : Region := ⟨s.sp - 96#64, 96⟩

structure OpeningEntry (base : Word) (s : Arm64.State) (input : Input) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  text : (final base).CodeLoaded s.mem
  aligned : s.spAligned = true
  stackSpace : 736 ≤ s.sp.toNat
  stackValid : (stackRegion s).Valid
  savedValid : (savedRegion s).Valid
  stateValid : (stateRegion s).Valid
  stateStack : (stateRegion s).Disjoint (savedRegion s)
  stateWrite : ∀ p, (stateRegion s).Contains p → s.mem.canWrite p 1 = true
  stackWrite : ∀ p, (stackRegion s).Contains p → s.mem.canWrite p 1 = true
  countRead : s.mem.canRead (s.readReg64 .x0 + 64#64) 8 = true
  count : s.mem.read64 (s.readReg64 .x0 + 64#64) = input.count

private theorem savedBase (s : Arm64.State) :
    (savedRegion s).base = (stackRegion s).base + BitVec.ofNat 64 640 := by
  change s.sp - 96#64 = s.sp - 736#64 + 640#64
  bv_omega

theorem frameGrants {base s input} (call : OpeningEntry base s input) :
    SeedFrameGrants s := by
  have aligned : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp call.aligned
  refine ⟨call.aligned, subAligned s.sp 96 (by have := call.stackSpace; omega) (by decide) aligned, ?_⟩
  intro i
  change s.mem.canWrite ((savedRegion s).base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rw [savedBase, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_write _ _ call.stackValid call.stackWrite _ _ (by
    change 640 + 8 * i.val + 8 ≤ 736
    have := i.isLt
    omega)

private theorem started_mem (s : Arm64.State) (grants : SeedFrameGrants s) :
    (finalStarted s).mem = frameMem s 96#64 :=
  (finalArgs_effect (finalSaved s)).memory.trans (seedFrame_enter .finalize s grants).memory

private theorem started_keepsState {base s input} (call : OpeningEntry base s input)
    (p : Word) (inside : (stateRegion s).Contains p) :
    (finalStarted s).mem.cells p = s.mem.cells p := by
  have outside : ¬(savedRegion s).Contains p := fun hit => call.stateStack p ⟨inside, hit⟩
  have distance := caller_outside_delta _ call.savedValid p outside
  have after := congrArg (fun m : Arm64.Memory => m.cells p) (started_mem s (frameGrants call))
  apply after.trans
  unfold frameMem
  exact writeWords_outside _ _ _ _ _ distance

private theorem started_count {base s input} (call : OpeningEntry base s input) :
    (finalStarted s).mem.read64 (s.readReg64 .x0 + 64#64) = input.count := by
  refine Eq.trans ?_ call.count
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
  exact started_keepsState call _ (caller_region_contains_offset _ call.stateValid _ (by
    change 64 + j.val < 200
    have := j.isLt
    omega))

structure PaddingEntry (base : Word) (s : Arm64.State) (input : Input) : Prop where
  path : LinkedPath s (finalStarted s)
  pc : (finalStarted s).pc = base + 40#64
  live : (finalStarted s).status = .Running
  text : (final base).CodeLoaded (finalStarted s).mem
  stack : (finalStarted s).sp = s.sp - 96#64
  state : (finalStarted s).readReg64 .x19 = s.readReg64 .x0
  digest : (finalStarted s).readReg64 .x20 = s.readReg64 .x1
  buffer : (finalStarted s).readReg64 .x21 = s.readReg64 .x0 + 72#64
  grants : PadInput (finalStarted s) input.count
  unchanged : ∀ p, (stateRegion s).Contains p → (finalStarted s).mem.cells p = s.mem.cells p

theorem opening_replays {base s input} (call : OpeningEntry base s input) :
    PaddingEntry base s input := by
  let start := finalStarted s
  let frame := frameGrants call
  obtain ⟨path, pc, live⟩ := start_replays base s frame call.pc call.text call.live
  have text := path.keepCode call.text
  obtain ⟨_, events, native, forms⟩ := path
  obtain ⟨observations, replay⟩ := (show LinkedPath s start from LinkedPath.from native (linkLocal forms))
  have registers := finalStart_effect s frame
  have stack : start.sp = s.sp - 96#64 :=
    (finalArgs_effect (finalSaved s)).stack.trans
      ((seedFrame_enter .finalize s frame).stack.trans (BitVec.sub_zero _))
  have canWrite (off : Nat) (fit : off < 128) :
      start.mem.canWrite (start.readReg64 .x21 + BitVec.ofNat 64 off) 1 = true := by
    rw [registers.2.2, BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
    exact replay.keepsWritable _ _ (caller_region_write _ _ call.stateValid call.stateWrite _ _ (by
      change 72 + off + 1 ≤ 200
      omega))
  have mask : input.count &&& 127#64 = BitVec.ofNat 64 (input.count.toNat % 128) := by
    apply BitVec.eq_of_toNat_eq
    have fit := (Nat.mod_lt input.count.toNat (by decide : 0 < 128)).trans (by decide : 128 < 2^64)
    rw [Crypto.Reference.SHA512Digest.tailCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  refine ⟨⟨observations, replay⟩, pc, live, text, stack, registers.1, registers.2.1, registers.2.2, ⟨⟨?_, ?_, ?_⟩, ?_⟩,
    started_keepsState call⟩
  · rw [registers.1]
    exact started_count call
  · rw [registers.1]
    exact replay.keepsReadable _ _ call.countRead
  · rw [mask]
    exact canWrite _ (Nat.mod_lt _ (by decide))
  · intro off _ fit
    exact canWrite off fit

end Crypto.SHA512Final.ARM64

namespace Crypto.SHA512Final.ARM64

open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.ARM64 (FinalReplay SeedFrameGrants finalStarted)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot.ARM64 (padBlock padBlock_result padBranch_effect)

def TailLoaded (s : Arm64.State) (input : Input) : Prop :=
  ∀ i : Fin (input.count.toNat % 128),
    s.mem.read8 (s.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) = (input.tail.get i).toBitVec

def selected (s : Arm64.State) (input : Input) := paddingBranch s input.count

structure PaddingResult (base : Word) (s : Arm64.State) (input : Input) : Prop where
  path : LinkedPath s (selected s input)
  pc : (selected s input).pc = base + (if input.count.toNat % 128 < 112 then 128#64 else 92#64)
  live : (selected s input).status = .Running
  text : (final base).CodeLoaded (selected s input).mem
  stack : (selected s input).sp = s.sp - 96#64
  state : (selected s input).readReg64 .x19 = s.readReg64 .x0
  digest : (selected s input).readReg64 .x20 = s.readReg64 .x1
  buffer : (selected s input).readReg64 .x21 = s.readReg64 .x0 + 72#64
  tail : ∀ i : Fin (input.count.toNat % 128),
    (selected s input).mem.read8 (s.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) = (input.tail.get i).toBitVec
  marker : (selected s input).mem.read8 (s.readReg64 .x0 + 72#64 +
    BitVec.ofNat 64 (input.count.toNat % 128)) = 128#8
  zeros : ∀ i, input.count.toNat % 128 < i → i < 128 →
    (selected s input).mem.read8 (s.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i) = 0#8
  other : ∀ p, (stateRegion s).Contains p → 128 ≤ (p - (s.readReg64 .x0 + 72#64)).toNat →
    (selected s input).mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
theorem padding_replays {base s input} (call : OpeningEntry base s input) (inTail : TailLoaded s input) :
    PaddingResult base s input := by
  let start := finalStarted s
  let padded := padBlock start (input.count.toNat % 128)
  let out := selected s input
  have openPath := opening_replays call
  have pad := padBlock_result start input.count openPath.grants
  have branch := padBranch_effect padded input.count pad.storedCount
  obtain ⟨path, pc, live⟩ := finalThroughPad s (frameGrants call) openPath.grants call.pc call.text call.live
  have loaded := path.keepCode call.text
  obtain ⟨_, _, native, forms⟩ := path
  have buffer (off : Nat) : start.readReg64 .x21 + BitVec.ofNat 64 off =
      s.readReg64 .x0 + 72#64 + BitVec.ofNat 64 off :=
    congrArg (· + BitVec.ofNat 64 off) openPath.buffer
  have initialByte (i : Fin (input.count.toNat % 128)) :
      start.mem.read8 (s.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) = (input.tail.get i).toBitVec := by
    let address := s.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val
    have inside : (stateRegion s).Contains address := by
      dsimp only [address]
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
      have fit : 72 + i.val < 200 := Nat.add_lt_add_left
        (i.isLt.trans (Nat.mod_lt _ (by decide : 0 < 128))) 72
      exact caller_region_contains_offset _ call.stateValid _ fit
    exact (read8_of_cell address (openPath.unchanged address inside)).trans (inTail i)
  refine ⟨LinkedPath.from native (linkLocal forms), pc, live, loaded,
    branch.stack.trans (pad.stack.trans openPath.stack),
    branch.context.trans (pad.context.trans openPath.state),
    branch.output.trans (pad.output.trans openPath.digest),
    branch.buffer.trans (pad.buffer.trans openPath.buffer), ?_, ?_, ?_, ?_⟩
  · intro i
    change out.mem.read8 _ = _
    rw [show out.mem = padded.mem from branch.memory, ← buffer i.val, pad.message i.val i.isLt, buffer i.val]
    exact initialByte i
  · rw [show out.mem = padded.mem from branch.memory, ← buffer (input.count.toNat % 128)]
    exact pad.marker
  · intro i middle fit
    rw [show out.mem = padded.mem from branch.memory, ← buffer i]
    exact pad.zeros i middle fit
  · intro p inside far
    have outside : 128 ≤ (p - start.readReg64 .x21).toNat := by
      rw [openPath.buffer]; exact far
    exact (congrArg (fun m : Arm64.Memory => m.cells p) branch.memory).trans
      ((pad.outside p outside).trans (openPath.unchanged p inside))

end Crypto.SHA512Final.ARM64
