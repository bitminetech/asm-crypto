import Proofs.X25519.ARM64Affine
import Proofs.X25519.ARM64InverseEntry
import Proofs.X25519.ARM64SwapFrame
import Proofs.X25519.OutputContract

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay)
open Crypto.Baseline (Region)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.X25519.Add (FieldElement modulus)
open Crypto.Ed25519.Freeze.ARM64 (outputWords)
open EthLib.Base.ByteOrder (ofLE)

theorem final_mask_replay_bytes : checkStraightLine image 484 [finalMask] = true := by decide +kernel

structure FinishRun (base : BitVec 64) (s out : Arm64.State) (last : Bool) : Prop where
  maskPath : ∃ events, Replay (image base) s [finalMask] events (execute finalMask s)
  path : ∃ swapped, SwapPairAt base finalSwapSite1 finalSwapSite2 last (execute finalMask s) swapped ∧
    AffineRun base swapped out
  correct : ∀ {scalar u : FieldElement},
    project (fieldImage s.mem s.sp).residues last =
      ladderRemaining (decodeScalar scalar) (decodeU u % modulus) 255
        (LadderState.initial (decodeU u % modulus)) →
    ofLE (outputWords out).bytes = sharedCoordinate scalar u

theorem run_finish {base : BitVec 64} {s : Arm64.State} (last : Bool)
    (pc : s.pc = base + 484#64) (ready : WorkReady base s) (linked : swapCodeLoaded base s)
    (full : (⟨s.sp, 512⟩ : Region).Valid) (room : 224 ≤ s.sp.toNat)
    (previous : s.readReg64 .x22 = BitVec.ofNat 64 last.toNat) (loaded : InverseInputs base s)
    (read : ∀ p, (stackRegion s.sp 224).Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, (stackRegion s.sp 224).Contains p → s.mem.canWrite p 1 = true) :
    ∃ out, FinishRun base s out last := by
  let marked := execute finalMask s
  have mask := finalMask_effect s last previous
  have markedMem : marked.mem = s.mem := by unfold marked; rw [mask]; rfl
  have markedSp : marked.sp = s.sp := by unfold marked; rw [mask]; rfl
  have markedLive : marked.status = .Running := by unfold marked; rw [mask]; exact ready.running
  have path := fragment_replay final_mask_replay_bytes pc ready.top markedLive
  obtain ⟨swapped, swaps, fields, next⟩ := final_swap_invocations last pc ready linked full previous
  have sameStack := swaps.sp.trans markedSp
  have full' : (⟨swapped.sp, 512⟩ : Region).Valid := by rwa [sameStack]
  have room' : 224 ≤ swapped.sp.toNat := by rwa [sameStack]
  have code {p : Arm64.Program} (was : p.CodeLoaded s.mem) : p.CodeLoaded swapped.mem :=
    swaps.keeps_code (markedMem.symm ▸ was)
  have reading (p : BitVec 64) (hit : (stackRegion swapped.sp 224).Contains p) :
      swapped.mem.canRead p 1 = true := by
    rw [sameStack] at hit
    exact swaps.keeps_read p 1 (markedMem.symm ▸ read p hit)
  have writing (p : BitVec 64) (hit : (stackRegion swapped.sp 224).Contains p) :
      swapped.mem.canWrite p 1 = true := by
    rw [sameStack] at hit
    rw [swaps.keeps_write, markedMem]
    exact write p hit
  obtain ⟨out, affine⟩ := run_affine next swaps.grants
    ⟨code loaded.caller, code loaded.callee, code loaded.exponent⟩
    (inverse_entry swaps.grants room' full' reading writing) full'
  exact ⟨out, ⟨path, ⟨swapped, swaps, affine⟩, fun points => affine.correct fields points⟩⟩

theorem FinishRun.state {base : BitVec 64} {s out : Arm64.State} {last : Bool}
    (run : FinishRun base s out last)
    (previous : s.readReg64 .x22 = BitVec.ofNat 64 last.toNat) :
    out.pc = base + 660#64 ∧ out.sp = s.sp ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.status = .Running := by
  obtain ⟨_, swaps, affine⟩ := run.path
  have mask := finalMask_effect s last previous
  have stack : (execute finalMask s).sp = s.sp := by rw [mask]; rfl
  have dest : (execute finalMask s).readReg64 .x20 = s.readReg64 .x20 := by
    rw [mask, reg_advance]
    rfl
  exact ⟨affine.pc, affine.stack.trans (swaps.sp.trans stack), affine.destination.trans
    ((swaps.kept 20 (by decide) (by decide)).trans dest), affine.live⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem FinishRun.cells {base : BitVec 64} {s out : Arm64.State} {last : Bool}
    (run : FinishRun base s out last)
    (previous : s.readReg64 .x22 = BitVec.ofNat 64 last.toNat) (p : BitVec 64)
    (fields : ∀ slot : Slot, 32 ≤ (p - (s.sp + BitVec.ofNat 64 slot.offset)).toNat)
    (deep : ¬ (stackRegion s.sp 224).Contains p)
    (result : ¬ (slotRegion s.sp .temp).Contains p)
    (scratch : 64 ≤ (p - (s.sp - 64#64)).toNat) : out.mem.cells p = s.mem.cells p := by
  obtain ⟨_, swaps, affine⟩ := run.path
  obtain ⟨mid, first, second⟩ := swaps.swaps
  have mask := finalMask_effect s last previous
  have markedStack : (execute finalMask s).sp = s.sp := by rw [mask]; rfl
  have markedMem : (execute finalMask s).mem = s.mem := by rw [mask]; rfl
  have midStack := (first.effect.stack.trans (swapPrepared_stack finalSwapSite1 _)).trans markedStack
  have finalStack := swaps.sp.trans markedStack
  exact (affine.cellsOutside p (by rwa [finalStack]) (by rwa [finalStack])
    (by rw [finalStack]; exact fields .temp) (by rwa [finalStack])).trans
    ((second.slot_frame p (by simpa only [midStack] using fields)).trans
      ((first.slot_frame p (by simpa only [markedStack] using fields)).trans
        (congrArg (fun m : Arm64.Memory => m.cells p) markedMem)))

private theorem InvokedInverse.keeps_write {base : BitVec 64} {s out : Arm64.State}
    (run : InvokedInverse base s out) (p : BitVec 64) (n : Nat) :
    out.mem.canWrite p n = s.mem.canWrite p n := by
  obtain ⟨prepared, _, path, _, body⟩ := run.path
  have equal := replay_state path
  subst prepared
  change Invert.ARM64.LinkedReplay _ (swapPrepared invertSite s) _ out at body
  rw [body.canWrite_eq, swapPrepared_memory]

theorem FinishRun.keeps_write {base : BitVec 64} {s out : Arm64.State} {last : Bool}
    (run : FinishRun base s out last)
    (previous : s.readReg64 .x22 = BitVec.ofNat 64 last.toNat) (p : BitVec 64) (n : Nat) :
    out.mem.canWrite p n = s.mem.canWrite p n := by
  obtain ⟨_, swaps, affine⟩ := run.path
  obtain ⟨_, _, inverse, multiply, machine, _⟩ := affine.path
  rw [machine, (reduction_state _).1]
  have load : (runDecoded loadResult _).mem = _ :=
    (result_load_effect _ ((multiply.ready (inverse.ready swaps.grants)).aligned)
      ((multiply.ready (inverse.ready swaps.grants)).slots.reads .temp)).2.1
  rw [load, multiply.keeps_write, inverse.keeps_write, swaps.keeps_write,
    finalMask_effect s last previous]
  rfl

end Crypto.X25519.Ladder.ARM64
