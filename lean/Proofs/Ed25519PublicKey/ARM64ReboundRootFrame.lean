import Proofs.Ed25519PublicKey.ARM64ReboundRootReturn
import Proofs.Ed25519PublicKey.ARM64ReboundEncoderReference
import Proofs.Ed25519PublicKey.ARM64MulFrameRetention
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey (CallerGeometry outputRegion)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid stackRegion_slice)

private theorem rootFrameAddress (sp : Word) (i : Fin 12) (j : Fin 8) :
    sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      sp - 288#64 + BitVec.ofNat 64 (192 + 8 * i.val + j.val) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc,
    show 288#64 = 96#64 + 192#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem rootFrameOutsideOutput {windows : Bool} {base : Word} {s : Arm64.State}
    (geo : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (i : Fin 12) (j : Fin 8) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    32 ≤ (p - s.readReg64 .x1).toNat := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have valid := stackRegion_valid s.sp 1504 (by cases windows <;> exact geo.available)
  have fits : 1408 + 96 ≤ (stackRegion s.sp 1504).bytes := by change 1408 + 96 ≤ 1504; decide
  have scopeStack : stackAllocation (armProfile windows) s.sp = stackRegion s.sp 1504 := by cases windows <;> rfl
  have addr : p = (regionSlice (stackRegion s.sp 1504) 1408 96).base + BitVec.ofNat 64 (8 * i.val + j.val) := by
    rw [stackRegion_slice _ _ _ _ (by decide), BitVec.ofNat_add, ← BitVec.add_assoc]
  have inside : (stackAllocation (armProfile windows) s.sp).Contains p := by
    rw [scopeStack]
    apply regionSlice_inside _ 1408 96 valid fits
    rw [addr]
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ valid fits) _ (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega)
  change 32 ≤ (p - s.readReg64 .x1).toNat
  by_contra! touches
  have output : (outputRegion (s.readReg64 .x1)).Contains p := by
    rw [← address_reconstruct (s.readReg64 .x1) p]
    exact caller_region_contains_offset _ geo.outputValid _ touches
  exact geo.stackOutput p ⟨inside, output⟩

private theorem frameCellAt (before after : Arm64.State) (p q : Word)
    (position : p = q) (same : after.mem.cells q = before.mem.cells q) :
    after.mem.cells p = before.mem.cells p :=
  (congrArg after.mem.cells position).trans (same.trans (congrArg before.mem.cells position.symm))

private theorem mergeFrameCell (a b c d e : Arm64.Memory) (p : Word)
    (encode : e.cells p = d.cells p) (mul : d.cells p = c.cells p)
    (expand : c.cells p = b.cells p) (start : b = a) : e.cells p = a.cells p :=
  encode.trans (mul.trans (expand.trans (congrArg (fun m => m.cells p) start)))

private theorem mark_keepsMemory (s : Arm64.State) : (markPublicKeyResult s).mem = s.mem := rfl
private theorem mark_keepsStack (s : Arm64.State) : (markPublicKeyResult s).sp = s.sp := rfl

attribute [local irreducible] mulReturned encodeReturned markPublicKeyResult rootEncodeEntry rootMultiplyEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem reboundRootFrame {windows : Bool} {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32}
    (openRoot : RootOpenMemory base s)
    (geo : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (expandedKeeps : KeepsRootSave s.sp (rootExpandEntry s) expanded)
    (point : PointStart base s expanded seed) (pointMemory : RootPointMemory base s expanded)
    (pointFinished : ReboundMulFinish base s expanded)
    (entry : RootEncodeStart base s (mulReturned (rootMultiplyEntry expanded)))
    (power : RootPowerEntry base s (mulReturned (rootMultiplyEntry expanded)))
    (finish : RootPowerFinish base s (mulReturned (rootMultiplyEntry expanded)))
    (encoder : RootEncoderFinish base s (mulReturned (rootMultiplyEntry expanded)))
    (dst : (rootEncodeEntry (mulReturned (rootMultiplyEntry expanded))).readReg64 .x0 = s.readReg64 .x1)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    PublicKeySavedFrame s (markPublicKeyResult (encodeReturned (base + 3792#64)
      (rootEncodeEntry (mulReturned (rootMultiplyEntry expanded))))) := by
  let target := rootMultiplyEntry expanded
  let multiplied := mulReturned target
  let enc := rootEncodeEntry multiplied
  let eb := base + 3792#64
  let encoded := encodeReturned eb enc
  have saved := reboundRootSaved_effect s openRoot.frame.aligned openRoot.frame.frameAligned openRoot.frame.write
  have encodeBack := reboundEncoderReturn geo entry power finish encoder dst
  have position : (markPublicKeyResult encoded).sp = (rootSaved s).sp := (mark_keepsStack encoded).trans (encodeBack.2.trans saved.1.symm)
  have pows := reboundEncoderBindings entry power finish encoder
  have fields := encoder_fieldsFromPower encoder.place pows
  refine reboundRootSavedFrame s _ openRoot.frame.aligned openRoot.frame.frameAligned openRoot.frame.write read position ?_
  intro i j
  let p := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  let off := 192 + 8 * i.val + j.val
  have slot (cpu : Arm64.State) (same : cpu.sp = s.sp - 288#64) :
      p = cpu.sp + BitVec.ofNat 64 off :=
    (rootFrameAddress s.sp i j).trans (congrArg (· + BitVec.ofNat 64 off) same.symm)
  have away : 32 ≤ (p - enc.readReg64 .x0).toNat :=
    Eq.mpr (congrArg (fun a : Word => 32 ≤ (p - a).toNat) dst) (rootFrameOutsideOutput geo i j)
  have fromEncoding := encoder_keepsAtAddress encoder.place pows fields encoder.restore
    p off (by have := i.isLt; have := j.isLt; dsimp only [off]; omega) (slot enc entry.stack).symm away
  have output : target.readReg64 .x0 = target.sp + 64#64 :=
    point.output.trans (congrArg (· + 64#64) point.stack.symm)
  let g := pointMemory.grants
  have fromMultiply := pointMultiply_keepsAbove pointFinished.placement g.frame g.table g.neutral
    pointFinished.resources pointFinished.tail pointFinished.abi output off (by dsimp only [off]; omega)
    (by have := i.isLt; have := j.isLt; dsimp only [off]; omega)
  have move := slot target point.stack
  have kept : multiplied.mem.cells p = target.mem.cells p :=
    frameCellAt target multiplied p _ move fromMultiply
  have onSaved : expanded.mem.cells p = (rootExpandEntry s).mem.cells p := by
    rw [show p = s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val + j.val) by
      dsimp only [p]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact expandedKeeps ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  have encodeKept : encoded.mem.cells p = multiplied.mem.cells p :=
    fromEncoding.trans (congrArg (fun m : Arm64.Memory => m.cells p) entry.memory)
  have mulKept : multiplied.mem.cells p = expanded.mem.cells p :=
    kept.trans (congrArg (fun m : Arm64.Memory => m.cells p) (pointArguments expanded).2.2.2.2.2)
  have composed := mergeFrameCell (rootSaved s).mem (rootExpandEntry s).mem expanded.mem multiplied.mem encoded.mem
    p encodeKept mulKept onSaved (rootExpand_memory s)
  exact (congrArg (fun m : Arm64.Memory => m.cells p) (mark_keepsMemory encoded)).trans composed

end Crypto.Ed25519.PublicKey.ARM64.Rebound
