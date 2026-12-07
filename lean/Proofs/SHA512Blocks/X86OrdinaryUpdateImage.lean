import Proofs.SHA512Blocks.X86OrdinaryUpdateReturn

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

set_option maxRecDepth 8192 in
theorem ordinaryAfterBlocksImageByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val)
    (inside : (callMemory base s extent).image.Contains p) :
    (afterBlocks (updateEntry s)).mem.read p = s.mem.read p := by
  let entry := updateEntry s
  by_cases noBlocks : blockCount entry = 0#64
  · have descriptor := ordinaryUpdateDescriptor caller
    have gate := ordinaryUpdateGate caller
    have suffix := (MachineSeedPath.fragment descriptor.admission).trans
      ((MachineSeedPath.fragment gate.refill).trans (MachineSeedPath.fragment gate.gate))
    change (afterBlocks entry).mem.read p = _
    rw [afterBlocks, if_pos noBlocks]
    exact (pathKeepsByte suffix p (imageUnwritable caller p inside)).trans
      (ordinaryUpdateSavedOutside caller p (caller.memory.frame_outside (.inr (.inr inside))))
  · let core := compressorEntry entry
    let n := blockCount entry
    have sub := ordinaryBlockSubcall caller noBlocks
    have shape := ordinaryBlockDispatch caller noBlocks
    have stack : frame core = regionSlice (callMemory base s extent).frame 0 696 := by
      unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
      rw [show core.regs.get .rsp = _ from shape.stack, BitVec.sub_sub, BitVec.sub_sub]
      change (⟨s.regs.get .rsp - 1032#64, 696⟩ : Region) =
        ⟨(callMemory base s extent).frame.base + 0#64, 696⟩
      rw [BitVec.add_zero]
      rfl
    have hash : (addresses core).hashRegion = regionSlice (callMemory base s extent).frame 768 64 := by
      unfold Addresses.hashRegion addresses hashAddress regionSlice
      exact congrArg (fun q : Val => Region.mk q 64) (shape.context.trans (callerFrameAddress s 264 (by decide)))
    have frameApart : ¬ (frame core).Contains p := fun inStack =>
      caller.memory.frameImage p ⟨regionSlice_inside _ 0 696 caller.memory.frameValid
        (by change 0 + 696 ≤ 1032; decide) p (stack ▸ inStack), inside⟩
    have stateApart : ¬ (addresses core).hashRegion.Contains p := fun inHash =>
      caller.memory.frameImage p ⟨regionSlice_inside _ 768 64 caller.memory.frameValid
        (by change 768 + 64 ≤ 1032; decide) p (hash ▸ inHash), inside⟩
    change (afterBlocks entry).mem.read p = _
    rw [afterBlocks, if_neg noBlocks]
    exact (sub.result.outside p (caller_outside_delta _ sub.entry.geometry.frameValid p frameApart)
      (caller_outside_delta _ sub.entry.geometry.hashValid p stateApart)).trans
        (ordinaryBlockImageByte caller noBlocks p inside)

theorem ordinaryUpdateImageByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val)
    (inside : (callMemory base s extent).image.Contains p) :
    (tailReturned (afterBlocks (updateEntry s)) (tailLength m)).mem.read p = s.mem.read p :=
  (pathKeepsByte (ordinaryUpdate_replays caller).close p (imageUnwritable caller p inside)).trans
    (ordinaryAfterBlocksImageByte caller p inside)

set_option maxRecDepth 8192 in
theorem ordinaryAfterBlocksOutside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val)
    (outside : ¬ (callMemory base s extent).frame.Contains p)
    (unwritable : ¬ (logicalAuthority base s m extent).writable p) :
    (afterBlocks (updateEntry s)).mem.read p = s.mem.read p := by
  let entry := updateEntry s
  by_cases noBlocks : blockCount entry = 0#64
  · have descriptor := ordinaryUpdateDescriptor caller
    have gate := ordinaryUpdateGate caller
    have suffix := (MachineSeedPath.fragment descriptor.admission).trans
      ((MachineSeedPath.fragment gate.refill).trans (MachineSeedPath.fragment gate.gate))
    change (afterBlocks entry).mem.read p = _
    rw [afterBlocks, if_pos noBlocks]
    exact (pathKeepsByte suffix p unwritable).trans
      (ordinaryUpdateSavedOutside caller p (caller_outside_delta _ caller.memory.frameValid p outside))
  · let core := compressorEntry entry
    let n := blockCount entry
    have sub := ordinaryBlockSubcall caller noBlocks
    have shape := ordinaryBlockDispatch caller noBlocks
    have stack : frame core = regionSlice (callMemory base s extent).frame 0 696 := by
      unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
      rw [show core.regs.get .rsp = _ from shape.stack, BitVec.sub_sub, BitVec.sub_sub]
      change (⟨s.regs.get .rsp - 1032#64, 696⟩ : Region) =
        ⟨(callMemory base s extent).frame.base + 0#64, 696⟩
      rw [BitVec.add_zero]
      rfl
    have hash : (addresses core).hashRegion = regionSlice (callMemory base s extent).frame 768 64 := by
      unfold Addresses.hashRegion addresses hashAddress regionSlice
      exact congrArg (fun q : Val => Region.mk q 64) (shape.context.trans (callerFrameAddress s 264 (by decide)))
    have frameApart : ¬ (frame core).Contains p := fun inStack =>
      outside (regionSlice_inside _ 0 696 caller.memory.frameValid
        (by change 0 + 696 ≤ 1032; decide) p (stack ▸ inStack))
    have stateApart : ¬ (addresses core).hashRegion.Contains p := fun inHash =>
      outside (regionSlice_inside _ 768 64 caller.memory.frameValid
        (by change 768 + 64 ≤ 1032; decide) p (hash ▸ inHash))
    change (afterBlocks entry).mem.read p = _
    rw [afterBlocks, if_neg noBlocks]
    exact (sub.result.outside p (caller_outside_delta _ sub.entry.geometry.frameValid p frameApart)
      (caller_outside_delta _ sub.entry.geometry.hashValid p stateApart)).trans
        (ordinaryBlockReadOnly caller noBlocks p (caller_outside_delta _ caller.memory.frameValid p outside) unwritable)

theorem ordinaryUpdateOutside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val)
    (outside : ¬ (callMemory base s extent).frame.Contains p)
    (unwritable : ¬ (logicalAuthority base s m extent).writable p) :
    (tailReturned (afterBlocks (updateEntry s)) (tailLength m)).mem.read p = s.mem.read p :=
  (pathKeepsByte (ordinaryUpdate_replays caller).close p unwritable).trans
    (ordinaryAfterBlocksOutside caller p outside unwritable)

end Crypto.SHA512Blocks.X86_64.Caller
