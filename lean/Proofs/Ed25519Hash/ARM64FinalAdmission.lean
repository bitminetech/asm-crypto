import Proofs.Ed25519Hash.ARM64FinalChild
import Proofs.Ed25519Hash.ARM64Streaming

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset caller_region_read)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restricted_read64 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write code_view)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input finalize)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.SHA512Final.ARM64 (OutputEntry OpeningEntry BorrowEntry BorrowGeometry imageRegion stateRegion
  savedRegion digestRegion scope TailLoaded ChainLoaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)
open Crypto.SHA512Blocks.ARM64.Caller (final)

abbrev shaBase (profile : LinkProfile) (base : Word) := base + shaBaseOffset profile

structure ClosingCall (profile : LinkProfile) (base : Word) extends StreamingCall profile base where
  finalCode : (final (shaBase profile base + 464#64)).CodeLoaded cpu.mem
  digestValid : (⟨cpu.readReg64 .x3, 64⟩ : Region).Valid
  digestFrame : (⟨cpu.readReg64 .x3, 64⟩ : Region).Disjoint (openingFrame cpu)
  digestImage : (⟨cpu.readReg64 .x3, 64⟩ : Region).Disjoint (shaRegion profile base)
  digestWrite : ∀ p, (⟨cpu.readReg64 .x3, 64⟩ : Region).Contains p → cpu.mem.canWrite p 1 = true

noncomputable def finalView (base : Word) (s : State) :=
  s.setMem (restrictMem (scope base s) s.mem)

def finalFrame (s : State) := Crypto.SHA512Final.ARM64.stackRegion s

set_option maxRecDepth 14000 in
set_option maxHeartbeats 850000 in
theorem admitFinal {profile : LinkProfile} {base : Word} (c : ClosingCall profile base)
    (s : State) {events : List InstructionObservation} (prior : LinkedReplay c.cpu events s)
    (pc : s.pc = shaBase profile base + 464#64) (live : s.status = .Running)
    (sp : s.sp = c.cpu.sp - 336#64) (context : s.readReg64 .x0 = s.sp)
    (dest : s.readReg64 .x1 = c.cpu.readReg64 .x3)
    (state : StateMatches s.mem s.sp c.toStreamingCall.fullInput)
    (image : UpdateLinkMemory profile base s) :
    let view := finalView (shaBase profile base) s
    OutputEntry (shaBase profile base) view c.toStreamingCall.fullInput ∧
      TailLoaded view c.toStreamingCall.fullInput ∧ ChainLoaded view c.toStreamingCall.fullInput := by
  let sha := shaBase profile base
  let view := finalView sha s
  let frame := openingFrame c.cpu
  let scope := scope sha s
  let input := c.toStreamingCall.fullInput
  have valid : frame.Valid := Crypto.HMACSHA256.stackRegion_valid _ _ c.opening.space
  have ctxEq : stateRegion view = regionSlice frame 752 200 := by
    change (⟨s.readReg64 .x0, 200⟩ : Region) = _
    rw [context, sp]
    exact (Crypto.HMACSHA256.stackRegion_slice c.cpu.sp 1088 752 200 (by decide)).symm
  have stackEq : finalFrame view = regionSlice frame 16 736 := by
    change (⟨s.sp - 736#64, 736⟩ : Region) = _
    rw [sp, BitVec.sub_sub]
    exact (Crypto.HMACSHA256.stackRegion_slice c.cpu.sp 1088 16 736 (by decide)).symm
  have savedEq : savedRegion view = regionSlice frame 656 96 := by
    change (⟨s.sp - 96#64, 96⟩ : Region) = _
    rw [sp, BitVec.sub_sub]
    exact (Crypto.HMACSHA256.stackRegion_slice c.cpu.sp 1088 656 96 (by decide)).symm
  have destEq : digestRegion view = ⟨c.cpu.readReg64 .x3, 64⟩ := by
    unfold digestRegion
    change (⟨s.readReg64 .x1, 64⟩ : Region) = _
    rw [dest]
  have ctxIn (p : Word) (hit : (stateRegion view).Contains p) : frame.Contains p :=
    regionSlice_inside _ _ _ valid (by decide : 752 + 200 ≤ 1088) p (ctxEq ▸ hit)
  have stIn (p : Word) (hit : (finalFrame view).Contains p) : frame.Contains p :=
    regionSlice_inside _ _ _ valid (by decide : 16 + 736 ≤ 1088) p (stackEq ▸ hit)
  have rights : ScopedPermissions scope view.mem := by
    have h := restricted_scope scope s.mem
    exact ⟨h.read, h.exec, h.write⟩
  have ctxValid : (stateRegion view).Valid :=
    ctxEq.symm ▸ regionSlice_valid _ _ _ valid (by decide : 752 + 200 ≤ 1088)
  have ctxRead (p : Word) (hit : (stateRegion view).Contains p) : view.mem.canRead p 1 = true :=
    restrict_byte_read (.inr (.inl hit)) (prior.keepsReadable p 1 (c.frameRead p (ctxIn p hit)))
  have exactState : readInput view.mem (view.readReg64 .x0) = input := by
    change readInput (restrictMem scope s.mem) (s.readReg64 .x0) = input
    rw [restrictedInput, context]
    exact input_eq_of_components _ _ state.chain state.count state.tail
  have countRead : view.mem.canRead (view.readReg64 .x0 + 64#64) 8 = true :=
    caller_region_read _ (stateRegion view) ctxValid ctxRead 64 8 (by change 64 + 8 ≤ 200; decide)
  have count : view.mem.read64 (view.readReg64 .x0 + 64#64) = input.count :=
    congrArg Input.count exactState
  have aligned : view.spAligned = true := by
    apply beq_iff_eq.mpr
    change s.sp &&& 15#64 = 0#64
    rw [sp]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 336 (by have := c.opening.space; omega) (by decide) c.opening.aligned
  have space : 736 ≤ view.sp.toNat := by
    change 736 ≤ s.sp.toNat
    rw [sp, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 336 ≤ c.cpu.sp.toNat; have := c.opening.space; omega))]
    have := c.opening.space
    change 736 ≤ c.cpu.sp.toNat - 336
    omega
  have text : (final (sha + 464#64)).CodeLoaded view.mem := by
    apply code_view (prior.keepsCode c.finalCode)
    intro i hi
    have measured : (final (sha + 464#64)).code.length ≤ 1888 := by
      change (final 0#64).code.length ≤ 1888
      decide +kernel
    change i < (final (sha + 464#64)).code.length at hi
    refine .inl ?_
    change (imageRegion sha).Contains ((sha + 464#64) + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 464 = 464#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (imageRegion sha) image.valid _ (by
      change 464 + i < 2352
      omega)
  have blocks : (Crypto.SHA512Block.ARM64.blockProgram (sha + 704#64)).CodeLoaded view.mem := by
    have addr : sha + 704#64 = updateBase profile base + 544#64 := by
      change sha + 704#64 = sha + 160#64 + 544#64
      rw [BitVec.add_assoc sha]
      rfl
    rw [addr]
    apply code_view image.blocks
    intro i hi
    have measured : (Crypto.SHA512Block.ARM64.blockProgram (updateBase profile base + 544#64)).code.length ≤ 1648 := by
      change (Crypto.SHA512Block.ARM64.blockProgram 0#64).code.length ≤ 1648
      decide +kernel
    refine .inl ?_
    rw [← addr]
    change (imageRegion sha).Contains ((sha + 704#64) + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 704 = 704#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (imageRegion sha) image.valid _ (by
      change 704 + i < 2352
      omega)
  have openEntry : OpeningEntry (sha + 464#64) view input :=
    ⟨pc, live, text, aligned, space, by
      change (finalFrame view).Valid
      rw [stackEq]
      exact regionSlice_valid _ _ _ valid (by decide : 16 + 736 ≤ 1088),
      savedEq.symm ▸ regionSlice_valid _ _ _ valid (by decide : 656 + 96 ≤ 1088), ctxValid,
      fun p h => regionSlices_disjoint _ 656 96 752 200 valid (by decide) (by decide : 752 + 200 ≤ 1088)
        p ⟨savedEq ▸ h.2, ctxEq ▸ h.1⟩,
      fun p h => restrict_byte_write (.inl h) (prior.keepsWritable p 1 (c.opening.frameWrite p (ctxIn p h))),
      fun p h => restrict_byte_write (.inr (.inr h)) (prior.keepsWritable p 1 (c.opening.frameWrite p (stIn p h))),
      countRead, count⟩
  have geom : BorrowGeometry sha view input :=
    ⟨openEntry, image.valid, fun p h => c.initLink.separate p ⟨ctxIn p h.1, h.2⟩,
      fun p h => c.initLink.separate p ⟨stIn p h.1, h.2⟩, fun p h =>
        regionSlices_disjoint _ 16 736 752 200 valid (by decide) (by decide : 752 + 200 ≤ 1088)
          p ⟨stackEq ▸ h.2, ctxEq ▸ h.1⟩⟩
  have borrow : BorrowEntry sha view input :=
    ⟨geom, rights, destEq.symm ▸ c.digestImage, ctxRead,
      fun p h => restrict_byte_read (.inr (.inr (.inr h))) (prior.keepsReadable p 1 (c.frameRead p (stIn p h))),
      fun p h => restrict_byte_read (.inl h) (image.readable p h), blocks, ?_, ?_⟩
  · refine ⟨⟨borrow, destEq.symm ▸ c.digestValid, fun p h => c.digestFrame p ⟨destEq ▸ h.1, ctxIn p h.2⟩,
      fun p h => c.digestFrame p ⟨destEq ▸ h.1, stIn p h.2⟩,
      fun p h => restrict_byte_write (.inr (.inl h)) (prior.keepsWritable p 1 (c.digestWrite p (destEq ▸ h)))⟩,
      by change TailLoaded view input; rw [← exactState]; exact readInput_tail view,
      by change ChainLoaded view input; rw [← exactState]; exact readInput_chain view⟩
  · exact (restricted_read64 _ _ _).trans (by
      rw [show sha + 2344#64 = updateBase profile base + 2184#64 by
        change sha + 2344#64 = sha + 160#64 + 2184#64
        rw [BitVec.add_assoc sha]
        rfl]
      exact image.single)
  · intro i
    exact (restricted_read64 _ _ _).trans (by
      rw [show sha + 1640#64 = updateBase profile base + 1480#64 by
        change sha + 1640#64 = sha + 160#64 + 1480#64
        rw [BitVec.add_assoc sha]
        rfl]
      exact image.table i)

end Crypto.Ed25519.Hash.ARM64
