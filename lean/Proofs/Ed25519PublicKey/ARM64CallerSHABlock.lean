import Proofs.Ed25519PublicKey.ARM64CallerSHAPadding

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (address_delta address_reconstruct caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Block.RISCV64 (wordOffset)

abbrev callerSHABlock (windows : Bool) (s : Arm64.State) :=
  finalBlockEntry (finalStarted (callerSHAFinalState windows s))

def roundTableAddress (windows : Bool) (base : Word) : Word :=
  if windows then base + 26672#64 else base - 704#64

def CallerRoundTable (windows : Bool) (base : Word) (s : Arm64.State) : Prop :=
  ∀ i : Fin 80, s.mem.canRead (roundTableAddress windows base + wordOffset i.val) 8 = true ∧
    s.mem.read64 (roundTableAddress windows base + wordOffset i.val) = roundConstant i

private theorem table_position (windows : Bool) (base : Word) :
    base + 832#64 + expandHashOffset windows + 384#64 + 240#64 + 16#64 + 912#64 =
      roundTableAddress windows base := by
  cases windows <;> simp [roundTableAddress, expandHashOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem table_contains {windows : Bool} {base : Word} {s : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (off : Nat) (fit : off < 640) :
    (literalRegion (armProfile windows) base .roundConstants).Contains
      (roundTableAddress windows base + BitVec.ofNat 64 off) := by
  have valid := geometry.literalExtent .roundConstants
  cases windows
  · rw [roundTableAddress, if_neg Bool.false_ne_true, BitVec.sub_eq_add_neg]
    exact caller_region_contains_offset _ valid off fit
  · exact caller_region_contains_offset _ valid off fit

private theorem localDistance (root : Word) (d e n : Nat) (agree : d + n = e) :
    root - BitVec.ofNat 64 d = root - BitVec.ofNat 64 e + BitVec.ofNat 64 n := by
  rw [← agree, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem outsideTableStack {windows : Bool} {base : Word} {s : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (p : Word) (constant : (p - roundTableAddress windows base).toNat < 640) :
    640 ≤ (p - (s.sp - 1488#64)).toNat := by
  apply Nat.le_of_not_gt
  intro inStackBlock
  let off := (p - (s.sp - 1488#64)).toNat
  have byte := table_contains geometry _ constant
  rw [address_reconstruct] at byte
  have basePtr : (stackAllocation (armProfile windows) s.sp).base = s.sp - 1504#64 := by cases windows <;> rfl
  have offsetBound : 16 + off < (stackAllocation (armProfile windows) s.sp).bytes := by
    cases windows <;> change 16 + off < 1504 <;> omega
  have within := caller_region_contains_offset _ geometry.stackValid (16 + off) offsetBound
  have eval : (stackAllocation (armProfile windows) s.sp).base + BitVec.ofNat 64 (16 + off) = p := by
    rw [basePtr, BitVec.ofNat_add, ← BitVec.add_assoc, ← localDistance s.sp 1488 1504 16 (by decide)]
    exact address_reconstruct _ _
  exact geometry.literalStack .roundConstants p ⟨byte, eval ▸ within⟩

structure CallerSHABlockStage (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  path : LinkedPath s (callerSHABlock windows s)
  text : (blockProgram (base + 832#64 + expandHashOffset windows + 384#64 + 240#64)).CodeLoaded
    (callerSHABlock windows s).mem
  entry : (callerSHABlock windows s).pc = base + 832#64 + expandHashOffset windows + 384#64 + 240#64
  running : (callerSHABlock windows s).status = .Running
  stack : (callerSHABlock windows s).sp = s.sp - 848#64
  context : hashAddress (callerSHABlock windows s) = s.sp - 752#64
  source : (callerSHABlock windows s).readReg64 .x1 = s.sp - 680#64
  operands : OneBlockInput (callerSHABlock windows s)

theorem stackWords {windows : Bool} {base : Word} {s out : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (path : LinkedPath s out) (down off : Nat)
    (depth : down ≤ 1504) (fits : off + 8 ≤ down) :
    out.mem.canRead (s.sp - BitVec.ofNat 64 down + BitVec.ofNat 64 off) 8 = true ∧
    out.mem.canWrite (s.sp - BitVec.ofNat 64 down + BitVec.ofNat 64 off) 8 = true := by
  let index := 1504 - down
  rw [inStack s.sp down index (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (initStackRights call |>.transport path) (index + off) (by omega)

private theorem sourceDistance (s : Arm64.State) (i : Fin 16) (j : Fin 8) :
    128 ≤ (s.sp - 680#64 + wordOffset i.val + BitVec.ofNat 64 j.val - (s.sp - 1488#64)).toNat := by
  rw [localDistance s.sp 680 1488 808 (by decide), BitVec.add_assoc, BitVec.add_assoc, address_delta]
  unfold wordOffset
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
  omega

private theorem digestDistance (s : Arm64.State) (p : Word) (h : (p - (s.sp - 752#64)).toNat < 64) :
    640 ≤ (p - (s.sp - 1488#64)).toNat := by
  let off := (p - (s.sp - 752#64)).toNat
  have place : p = s.sp - 752#64 + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  rw [place, localDistance s.sp 752 1488 736 (by decide), BitVec.add_assoc, address_delta,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 736 + off < 2^64)]
  omega

set_option maxRecDepth 8192 in
theorem publicKey_shaBlockStage {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (padding : CallerSHAPadded windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (table : CallerRoundTable windows base s)
    (image : (blockProgram (base + 832#64 + expandHashOffset windows + 384#64 + 240#64)).CodeLoaded s.mem) :
    CallerSHABlockStage windows base s := by
  let start := finalStarted (callerSHAFinalState windows s)
  let block := callerSHABlock windows s
  let run := oneBlockEntry block
  obtain ⟨front, branch, pc, alive⟩ := finalBlock_enterFromPadded padding.pc padding.code padding.running
  have forms : [compressionBL].all linkedInstruction = true := by decide +kernel
  have entered : LinkedPath s block := padding.path.trans ((finalPath_linked front).trans (LinkedPath.from branch forms))
  obtain ⟨es, native⟩ := entered
  have path : LinkedPath s block := ⟨es, native⟩
  have positions := finalBlock_callView start
  have blockSP := positions.stack.trans padding.stack
  have blockCtx : hashAddress block = s.sp - 752#64 := positions.context.trans padding.context
  have blockBuf := positions.buffer.trans padding.buffer
  have view := oneBlockEntry_effect block positions.blocks
  have frame : run.sp = s.sp - 1488#64 := by
    rw [show run.sp = _ from view.stack, blockSP, BitVec.sub_sub]
    rfl
  have pCtx := view.hash.trans blockCtx
  have pBuf := view.source.trans blockBuf
  have pool : run.pc + 912#64 = roundTableAddress windows base := by
    rw [show run.pc = _ from view.pc, pc, table_position]
  have schedule (i : Fin 80) : run.mem.canRead (run.sp + wordOffset i.val) 8 = true ∧
      run.mem.canWrite (run.sp + wordOffset i.val) 8 = true := by
    rw [view.memory, frame]
    exact stackWords call path 1488 (8 * i.val) (by decide) (by have := i.isLt; omega)
  have hash (i : Fin 8) : run.mem.canRead (hashAddress run + wordOffset i.val) 8 = true ∧
      run.mem.canWrite (hashAddress run + wordOffset i.val) 8 = true := by
    rw [view.memory, pCtx]
    exact stackWords call path 752 (8 * i.val) (by decide) (by have := i.isLt; omega)
  have load : LoadInputGrant run := by
    refine ⟨view.inputCount, ?_, ?_, ?_⟩
    · intro i
      rw [view.memory, pBuf]
      exact (stackWords call path 680 (8 * i.val) (by decide) (by have := i.isLt; omega)).1
    · intro i
      rw [view.scheduleBase]
      exact (schedule ⟨i.val, by have := i.isLt; omega⟩).2
    · intro i j
      rw [pBuf, view.scheduleBase, frame]
      exact sourceDistance s i j
  have operands : CompressionInput run := by
    refine ⟨load, view.scheduleBase, fun i => (schedule i).1, fun i => (schedule i).2,
      ⟨fun i => (hash i).1, fun i => (hash i).2⟩, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [view.memory, pool]
      exact native.keepsReadable _ _ (table i).1
    · intro i
      rw [view.memory, pool, ← (table i).2]
      apply read64_eq_of_cells
      intro j
      unfold wordOffset
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      let p := roundTableAddress windows base + BitVec.ofNat 64 (8 * i.val + j.val)
      have held := table_contains geometry (8 * i.val + j.val) (by have := i.isLt; have := j.isLt; omega)
      exact native.frame_outside_exclusive scope p (geometry.separates p (.inr (.inl ⟨.roundConstants, held⟩)))
    · intro p h
      rw [pCtx] at h
      rw [frame]
      exact digestDistance s p h
    · intro p h
      rw [pool] at h
      rw [frame]
      exact outsideTableStack geometry p h
  exact ⟨path, native.keepsCode image, pc, alive, blockSP, blockCtx, blockBuf, ⟨positions.blocks, operands⟩⟩

end Crypto.Ed25519.PublicKey.ARM64
