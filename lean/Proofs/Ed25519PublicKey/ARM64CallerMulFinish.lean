import Proofs.Ed25519PublicKey.ARM64CallerMulStart
import Proofs.Ed25519PublicKey.ARM64CallerMulABI
import Proofs.Ed25519PublicKey.ARM64MulOutputTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.Reference.SHA512Block (Word)

private theorem copySeparation (root : Word) (i : Fin 4) (j : Fin 128) :
    32 ≤ (root - 768#64 + BitVec.ofNat 64 j.val -
      (root - 224#64 + BitVec.ofNat 64 (32 * i.val))).toNat := by
  rw [inStack root 768 736 (by decide), inStack root 224 1280 (by decide),
    BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, shifted_delta]
  exact (show ∀ (x : Fin 4) (y : Fin 128),
      32 ≤ (BitVec.ofNat 64 (736 + y.val) - BitVec.ofNat 64 (1280 + 32 * x.val)).toNat
    by decide +kernel) i j

private theorem mulCopy_fromStack {root : Word} {s : Arm64.State}
    (stack : s.sp = root - 768#64) (dst : s.readReg64 .x19 = root - 224#64)
    (rights : PointStackGrants root s) : MulOutputCopyAccess s := by
  apply mulCopy_fromGrants
  · intro i j
    rw [stack, inStack root 768 736 (by decide), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact (rights (736 + (32 * i.val + 8 * j.val)) (by have := i.isLt; have := j.isLt; omega)).1
  · intro i j
    rw [mulDest, dst, inStack root 224 1280 (by decide), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact (rights (1280 + (32 * i.val + 8 * j.val)) (by have := i.isLt; have := j.isLt; omega)).2
  · intro i j
    rw [stack, mulDest, dst]
    exact copySeparation root i j

private theorem restoreStatus (u : Arm64.State) (locals : BitVec 12)
    (aligned : ((u.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, u.mem.canRead (u.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded (callerLeave locals) u).status = u.status := by
  rw [leave_caller u locals aligned readable]
  rfl

private theorem returnedFrameStatus (s : Arm64.State) (tail : MulReturnMath s) :
    (mulReturned s).status = (mulOutput s).status :=
  restoreStatus (mulOutput s) 384#12 tail.aligned tail.readable

structure CallerMulFinish (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  placement : PointMulPlacement (base + 2352#64) (publicKeyMultiplyEntry windows s)
  resources : ∀ n < 256, MulRoundResources (mulPrefix (publicKeyMultiplyEntry windows s) n)
  tail : MulReturnMath (publicKeyMultiplyEntry windows s)
  abi : SeedFrameRestored (publicKeyMultiplyEntry windows s) (mulOutput (publicKeyMultiplyEntry windows s))
    (publicKeyMultiplied windows s)
  path : LinkedPath s (publicKeyMultiplied windows s)

private theorem outputAddress {windows : Bool} {base : Word} {s : Arm64.State}
    (entry : CallerPointEntry windows base s) :
    (publicKeyMultiplyEntry windows s).readReg64 .x0 = s.sp - 224#64 := by
  have args := publicKeyMultiply_arguments windows s
  have before := args.2.2.2.2.1.symm.trans entry.entrySP
  rw [args.1, before, show 288#64 = 224#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem publicKey_mulFinishFromStart {windows : Bool} {base : Word} {s : Arm64.State}
    (start : CallerMulStart windows base s) : CallerMulFinish windows base s := by
  let m := publicKeyMultiplyEntry windows s
  let mb := base + 2352#64
  let finished := mulFinished m
  have last := mulPrefix_fromEntry start.loop start.counter 256 (by decide)
  have prefixPath : LinkedPath (mulEntered m) finished := last.path
  have through := start.path.trans prefixPath
  have stack : finished.sp = s.sp - 768#64 := last.stack
  have dst : finished.readReg64 .x19 = s.sp - 224#64 := last.destination.trans start.output
  have rights := start.loop.rights.transport prefixPath
  have copy := mulCopy_fromStack stack dst rights
  have layout := mulOutputCode_cursorStatus finished copy
  have outPC : (mulOutput m).pc = mb + 412#64 := by
    rw [show (mulOutput m).pc = _ from layout.1, show finished.pc = mb + 312#64 from last.pc, BitVec.add_assoc]
    rfl
  have outLive : (mulOutput m).status = .Running := layout.2.trans last.live
  have outSP : (mulOutput m).sp = s.sp - 768#64 := by
    change (runDecoded mulOutputCode finished).sp = _
    rw [mulOutput_shape]
    exact (mulCopy_stack finished copy 4 (by decide)).trans stack
  have outFrame : (mulOutput m).sp + 384#64 = s.sp - 384#64 := by
    rw [outSP, show 768#64 = 384#64 + 384#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have tail : MulReturnMath m := by
    refine ⟨copy, dst.trans (outputAddress start.entry).symm, ?_, ?_⟩
    · rw [outFrame]
      exact beq_iff_eq.mpr (subAligned s.sp 384 (by have := start.loop.stackFits; omega) (by decide) start.loop.stackAligned)
    · intro j
      rw [outFrame, inStack s.sp 384 1120 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact mulOutputCopy_readable finished _ (rights (1120 + 8 * j.val) (by have := j.isLt; omega)).1
  have rounds (n : Fin 256) := mulRoundPlacements_fromEntry start.loop start.counter n
  obtain ⟨_, finishedRun⟩ := prefixPath
  have place : PointMulPlacement mb m :=
    ⟨start.placement, fun n => (rounds n).place, last.pc, finishedRun.keepsCode start.loop.mulText,
      outLive, outPC, (returnedFrameStatus m tail).trans outLive⟩
  have resources (i : Nat) (fits : i < 256) := (rounds ⟨i, fits⟩).backups
  have abi := pointMulABI_fromCaller s.sp m place start.entry.entrySP (outputAddress start.entry)
    start.grants.frame start.grants.table start.grants.neutral resources tail
  have path : LinkedPath s (publicKeyMultiplied windows s) := (pointMul_replays mb m place).linked |> start.entry.path.trans
  exact ⟨place, resources, tail, abi, path⟩

end Crypto.Ed25519.PublicKey.ARM64
