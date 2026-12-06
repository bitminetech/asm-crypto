import Proofs.SHA512OneShot.X86Caller
import Proofs.SHA512OneShot.FrameOffsets
import Proofs.Ed25519PublicKey.X86SeedWrapperInitResult

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.SHA512Block.X86_64 (wrapperImage wrapperInitImage)
open Crypto.Ed25519.PublicKey.X86_64 (SeedWrapperInitMemory SeedInitReferenceRead SeedWrapperInitPlacement
  WrapperInitializedView seedWrapperInit_placement seedWrapper_initializedView)

theorem codeAuthority {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (image : List (Array UInt8)) (off : Nat)
    (fit : off + byteLength image ≤ 2512) :
    CodeAuthority image (base + BitVec.ofNat 64 off) (logicalAuthority base s m extent) := by
  refine ⟨?_, ?_⟩
  · intro j inside
    let p := base + BitVec.ofNat 64 off + BitVec.ofNat 64 j
    have atCode : (callMemory base s extent).image.Contains p := by
      unfold p
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.memory.imageValid _ (by change off + j < 2512; omega)
    exact ⟨call.canonical p (.inl (.inl (.inr atCode))), atCode⟩
  · intro p atCode writable
    rcases writable with digest | frame
    · exact call.memory.digestImage p ⟨digest, atCode⟩
    · exact call.memory.frameImage p ⟨frame, atCode⟩

private theorem placeInitFrame (s : Cpu) :
    s.regs.get .rsp - 272#64 = s.regs.get .rsp - 1032#64 + 760#64 := by
  rw [show 1032#64 = 272#64 + 760#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem callerInitMemory {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : SeedWrapperInitMemory base (logicalAuthority base s m extent) s := by
  let memory := callMemory base s extent
  have frame (j : Nat) (inFrame : j < 272) :
      memory.frame.Contains (s.regs.get .rsp - 272#64 + BitVec.ofNat 64 j) := by
    rw [placeInitFrame, BitVec.add_assoc, ← show BitVec.ofNat 64 760 = 760#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.memory.frameValid _ (by change 760 + j < 1032; omega)
  have table (j : Nat) (inTable : j < 64) :
      memory.image.Contains (base + 2448#64 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2448 = 2448#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.memory.imageValid _ (by change 2448 + j < 2512; omega)
  refine ⟨call.entry, call.running, ?_, call.image.wrapper, ?_, call.image.initCode, ?_, ?_, ?_⟩
  · simpa using codeAuthority call wrapperImage 0 (by decide +kernel)
  · exact codeAuthority call wrapperInitImage 80 (by decide +kernel)
  · intro j h
    exact ⟨call.canonical _ (.inr (.inr (frame j h))), .inr (frame j h)⟩
  · intro j h
    have inside := frame j (by omega)
    exact ⟨call.canonical _ (.inr (.inr inside)), .inl (.inr (.inr (.inl inside)))⟩
  · intro j h
    have inside := table j h
    exact ⟨call.canonical _ (.inl (.inl (.inr inside))), .inl (.inr (.inr (.inr inside)))⟩

theorem callerInitData {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : SeedInitReferenceRead base s := by
  refine ⟨?_, ?_⟩
  · intro j
    let p := base + 2448#64 + BitVec.ofNat 64 j.val
    have inside : (callMemory base s extent).image.Contains p := by
      unfold p
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2448 = 2448#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.memory.imageValid _ (by
        change 2448 + j.val < 2512
        have := j.isLt
        omega)
    have ctx : s.regs.get .rsp - 264#64 = (callMemory base s extent).frame.base + 768#64 := by
      change s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1032#64 + 768#64
      rw [show 1032#64 = 264#64 + 768#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    rw [ctx]
    exact frameOffset _ _ 768 1032 72 (by decide) (by decide) (call.memory.frame_outside (.inr (.inr inside)))
  · simpa using ((codeAuthority call wrapperImage 0 (by decide +kernel)).code 31 (by decide +kernel)).1

theorem callerInitPlacement {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : SeedWrapperInitPlacement base (logicalAuthority base s m extent) s :=
  seedWrapperInit_placement (callerInitMemory call)

theorem callerInitialized {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : WrapperInitializedView base s :=
  seedWrapper_initializedView (callerInitMemory call) (callerInitData call)

end Crypto.SHA512OneShot.X86_64
