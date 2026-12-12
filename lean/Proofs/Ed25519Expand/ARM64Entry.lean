import Proofs.Ed25519Expand.ARM64Matched
import Proofs.Ed25519Expand.Memory
import Proofs.SHA512OneShot.ARM64Observed

namespace Crypto.Ed25519.Expand.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset read8_of_cell)
open Crypto.Ed25519.PublicKey.ARM64
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned regionSlice
  regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (stack_mask)
open Crypto.Keccak256 (machineAuthority)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot (memoryView PermissionView)

abbrev shaBase (profile : LinkProfile) (base : Word) := base + expandHashOffset profile

def memory (profile : LinkProfile) (base : Word) (s : Arm64.State) : Memory :=
  ⟨⟨s.readReg64 .x0, 32⟩, ⟨s.readReg64 .x1, 64⟩, stackRegion s.sp 1216,
    ⟨base, 156⟩, ⟨shaBase profile base, 2352⟩, ⟨shaBase profile base, 1640⟩⟩

structure Invocation (base : Word) (profile : LinkProfile) where
  cpu : Arm64.State
  seed : Vector UInt8 32
  space : 1216 ≤ cpu.sp.toNat
  stackAlign : cpu.sp.toNat % 16 = 0
  digestAlign : (cpu.readReg64 .x1).toNat % 8 = 0
  pc : cpu.pc = base
  live : cpu.status = .Running
  layout : (memory profile base cpu).Layout
  grants : PermissionView (memory profile base cpu).policy cpu.mem
  seedBytes : ∀ i : Fin 32, cpu.mem.read8 (cpu.readReg64 .x0 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  code : (expandProgram profile base).CodeLoaded (memoryView (memory profile base cpu).policy cpu.mem)
  shaCode : LinkedImage (shaBase profile base) (memoryView (memory profile base cpu).policy cpu.mem)

abbrev Invocation.memory {base profile} (c : Invocation base profile) := Crypto.Ed25519.Expand.ARM64.memory profile base c.cpu
abbrev Invocation.view {base profile} (c : Invocation base profile) :=
  c.cpu.setMem (memoryView c.memory.policy c.cpu.mem)

private theorem Invocation.writeFrame {base profile} (c : Invocation base profile)
    (off n : Nat) (fit : off + n ≤ 1216) :
    c.view.mem.canWrite (c.view.sp - 1216#64 + BitVec.ofNat 64 off) n = true :=
  caller_region_write _ _ c.layout.frameValid
    (fun p hit => c.memory.writeOne c.layout _ p (.inr hit)) off n fit

private theorem Invocation.readFrame {base profile} (c : Invocation base profile)
    (off n : Nat) (fit : off + n ≤ 1216) :
    c.view.mem.canRead (c.view.sp - 1216#64 + BitVec.ofNat 64 off) n = true :=
  caller_region_read _ _ c.layout.frameValid
    (fun p hit => c.memory.readOne c.layout _ p (.inr (.inl hit))) off n fit

private theorem between (sp : Word) (off : Nat) (h : off ≤ 1216) :
    (sp - 1216#64) + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 (1216 - off) := by
  exact congrArg Region.base (stackRegion_slice sp 1216 off 0 h)

private theorem Invocation.alignedFrame {base profile} (c : Invocation base profile)
    (off : Nat) (offAligned : off % 16 = 0) (offLE : off ≤ 1216) :
    (c.view.sp - BitVec.ofNat 64 off) &&& 15#64 = 0#64 :=
  stack_mask _ (stackRegion_aligned c.view.sp off c.stackAlign offAligned (offLE.trans c.space))

def Invocation.frame {base profile} (c : Invocation base profile) : SnapshotFrameGrant c.view := by
  refine ⟨?_, c.alignedFrame 96 (by decide) (by decide), ?_⟩
  · exact beq_iff_eq.mpr (stack_mask _ c.stackAlign)
  · intro i
    have write := c.writeFrame (1120 + 8 * i.val) 8 (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, between _ 1120 (by decide)] at write
    exact write

private def runSave {base profile} (c : Invocation base profile) :=
  expand_linkedSaveFromCaller (s := c.view) c.pc c.live c.code c.frame.aligned c.frame.frameAligned c.frame.write

def Invocation.header {base profile} (c : Invocation base profile) : ExpandHeaderGrant (expandSaved c.view) := by
  obtain ⟨events, save⟩ := (runSave c).1.linked
  have sp := expandSaved_sp c.view c.frame
  refine ⟨?_, ?_⟩
  · apply beq_iff_eq.mpr
    change ((expandSaved c.view).sp &&& 15#64) = 0#64
    rw [sp]
    exact c.alignedFrame 160 (by decide) (by decide)
  intro i
  rw [sp]
  apply save.keepsWritable
  have write := c.writeFrame (1056 + 8 * i.val) 8 (by have := i.isLt; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, between _ 1056 (by decide)] at write
  exact write

private def runHeader {base profile} (c : Invocation base profile) :=
  expand_linkedHeaderFromCaller (s := c.view) (runSave c).2.1 (runSave c).2.2 ((runSave c).1.keepCode c.code) c.header

private theorem Invocation.preparedSource {base profile} (c : Invocation base profile) :
    (expandPayloadEntry c.view).readReg64 .x0 = c.view.readReg64 .x0 ∧
    (expandPayloadEntry c.view).mem = (expandHeader c.view).mem := by
  have setting := expandPayloadEntry_effect c.view
  have save := (Crypto.AES128CTR.ARM64.decoded_register_frame (· == 0) expandSave c.view (by decide +kernel)).regs 0 (by decide)
  exact ⟨setting.2.2.1.trans ((expandHeader_effect (expandSaved c.view) c.header).2.1.trans save), setting.2.2.2⟩

private theorem Invocation.preparedDestination {base profile} (c : Invocation base profile) :
    snapshotDst (expandPayloadEntry c.view) 24 = c.view.sp - 160#64 + 24#64 := by
  rw [snapshotDst, (expandPayloadEntry_effect c.view).2.1,
      show (expandHeader c.view).sp = _ from (expandHeader_effect (expandSaved c.view) c.header).1,
      expandSaved_sp c.view c.frame]
  rfl

def Invocation.payload {base profile} (c : Invocation base profile) :
    CoordinateSnapshotGrant (expandPayloadEntry c.view) .x0 0 24 := by
  obtain ⟨_, path⟩ := ((runSave c).1.trans (runHeader c).1).linked
  refine ⟨?_, ?_⟩
  · intro i
    rw [c.preparedSource.2, show snapshotSrc (expandPayloadEntry c.view) .x0 0 = c.view.readReg64 .x0 from by
      simp [snapshotSrc, c.preparedSource.1]]
    exact path.keepsReadable _ _ (caller_region_read _ _ c.layout.seedValid
      (fun p hit => c.memory.readOne c.layout _ p (.inl (.inl hit))) (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega))
  · intro i
    rw [c.preparedDestination, c.preparedSource.2]
    apply path.keepsWritable
    have write := c.writeFrame (1056 + (24 + 8 * i.val)) 8 (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, between _ 1056 (by decide), BitVec.ofNat_add, ← BitVec.add_assoc] at write
    exact write

theorem Invocation.preparedBytes {base profile} (c : Invocation base profile) :
    ∀ i : Fin 32, (expandPayloadEntry c.view).mem.read8
      ((expandPayloadEntry c.view).readReg64 .x0 + BitVec.ofNat 64 i.val) = c.seed[i.val].toBitVec := by
  intro i
  rw [c.preparedSource.1, c.preparedSource.2]
  obtain ⟨_, path⟩ := ((runSave c).1.trans (runHeader c).1).linked
  let p := c.view.readReg64 .x0 + BitVec.ofNat 64 i.val
  have seed := caller_region_contains_offset c.memory.seed c.layout.seedValid i.val i.isLt
  exact (read8_of_cell p (path.frame_outside_exclusive
    (c.memory.scoped c.layout c.cpu.mem) p (c.memory.noSharedWrite c.layout p (.inl seed)))).trans (c.seedBytes i)

def Invocation.prefixResult {base profile} (c : Invocation base profile) : ExpandPrefixResult profile base c.view :=
  expand_prefixFromEntry (s := c.view) c.frame c.header c.payload c.pc c.live c.code

end Crypto.Ed25519.Expand.ARM64
