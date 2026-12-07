import Proofs.SHA512Blocks.X86OrdinaryLastDispatch
import Proofs.SHA512Block.X86SeedDigestReference

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.SHA512OneShot.X86_64 (length_keepsReg)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText fragmentDataGrants_fromObservations
  observedDataGrants)

structure SHAEmitMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 168#64
  live : s.ms = none
  text : loaded final base s
  code : CodeAuthority final base auth
  source : ∀ j < 64, canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rbx + BitVec.ofNat 64 j)
  target : ∀ j < 64, canonical (s.regs.get .rbp + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rbp + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedSHAEmit_fromMemory {base auth s} (entry : SHAEmitMemory base auth s) :
    RepairedFinalAccess base auth s finalEmitCode := by
  have data : observedDataGrants auth finalEmitCode s := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      rw [finalEmitCode] at member
      obtain ⟨j, _, instr⟩ := List.mem_flatMap.mp member
      simp only [finalDigestWord, List.mem_cons, List.mem_nil_iff, or_false] at instr
      rcases instr with rfl | rfl | rfl <;> rfl
    · intro e observed a emitted p touched
      have present : a ∈ (blockObservation finalEmitCode s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨e, observed, emitted⟩
      obtain ⟨i, fit, read | write⟩ := finalEmit_data s entry.live a present
      · rw [read] at touched
        obtain ⟨j, span, rfl⟩ := touched
        rw [read]
        change j < 8 at span
        change canonical (digestAddress s i + BitVec.ofNat 64 j) = true ∧
          auth.readable (digestAddress s i + BitVec.ofNat 64 j)
        rw [digestAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.source _ (by omega)
      · rw [write] at touched
        obtain ⟨j, span, rfl⟩ := touched
        rw [write]
        change j < 8 at span
        change canonical (digestTarget s i + BitVec.ofNat 64 j) = true ∧
          auth.writable (digestTarget s i + BitVec.ofNat 64 j)
        rw [digestTarget, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.target _ (by omega)
  exact fragmentPlacement_fromText (off := 168) (by decide +kernel) entry.pc entry.text entry.code data
    (finalEmit_live s entry.live)

structure OrdinaryEmitPlacement (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  emit : RepairedFinalAccess (base + 496#64) rights
    (lastReturned (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))) finalEmitCode
  pc : (lastReturned (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).rip = base + 496#64 + 168#64
  frame : (lastReturned (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .rsp =
    s.regs.get .rsp - 328#64
  state : (lastReturned (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .rbx =
    s.regs.get .rsp - 264#64
  target : (lastReturned (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .rbp =
    s.regs.get .rsi
  live : (lastReturned (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).ms = none
  image : ∀ p, (⟨base, 2624⟩ : Region).Contains p →
    (lastReturned (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem.read p = s.mem.read p

private theorem emitStackOffset (p : Val) : p - 336#64 + 8#64 = p - 328#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem lastStackWindow {base : Val} {s core : Cpu} {extent : Nat}
    (sp : core.regs.get .rsp = s.regs.get .rsp - 336#64) :
    frame core = regionSlice (callMemory base s extent).frame 0 696 := by
  unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
  rw [sp, BitVec.sub_sub, BitVec.sub_sub]
  change (⟨s.regs.get .rsp - 1032#64, 696⟩ : Region) =
    ⟨(callMemory base s extent).frame.base + 0#64, 696⟩
  rw [BitVec.add_zero]
  rfl

private theorem keepEmissionImage {base : Val} {s core out : Cpu} {m : ByteList} {extent : Nat}
    {auth : Authority} {blocks : List Crypto.Reference.SHA512Block.Block}
    (caller : CallerEntry base s m extent auth) (p : Val) (inside : (⟨base, 2624⟩ : Region).Contains p)
    (effect : CompressorResult core out blocks)
    (stackAt : frame core = regionSlice (callMemory base s extent).frame 0 696)
    (stateAt : (addresses core).hashRegion = regionSlice (callMemory base s extent).frame 768 64)
    (stackValid : (frame core).Valid) (hashValid : (addresses core).hashRegion.Valid) :
    out.mem.read p = core.mem.read p := by
  have frameAway : ¬ (frame core).Contains p := fun h =>
    caller.memory.frameImage p ⟨regionSlice_inside _ 0 696 caller.memory.frameValid
      (by change 0 + 696 ≤ 1032; decide) p (stackAt ▸ h), inside⟩
  have stateAway : ¬ (addresses core).hashRegion.Contains p := fun h =>
    caller.memory.frameImage p ⟨regionSlice_inside _ 768 64 caller.memory.frameValid
      (by change 768 + 64 ≤ 1032; decide) p (stateAt ▸ h), inside⟩
  exact effect.outside p (caller_outside_delta _ stackValid p frameAway) (caller_outside_delta _ hashValid p stateAway)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem emitCoreImage {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (inside : (⟨base, 2624⟩ : Region).Contains p) :
    let ready := finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    (lastEntry ready).mem.read p = s.mem.read p := by
  have prep := ordinaryLengthInput caller
  have placed := ordinaryLastDispatch caller
  exact (ordinaryDigestImageByte caller placed.dispatch p inside).trans
    ((pathKeepsByte (MachineSeedPath.fragment placed.length) p (imageUnwritable caller p inside)).trans
      (prep.image p inside))

private theorem emitReturnResult (ready : Cpu) (admitted : Subcall (lastEntry ready) 1#64) :
    CompressorResult (lastEntry ready) (lastReturned ready) (argumentBlocks (snapshot (lastEntry ready) 1#64)) := by
  have one : (1#64).toNat = 1 := rfl
  exact Eq.mp (congrArg
    (fun n : Nat => CompressorResult (lastEntry ready) (returned n (lastEntry ready))
      (argumentBlocks (snapshot (lastEntry ready) 1#64))) one) admitted.result

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3400000 in
private theorem lastReturnImage {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (inside : (⟨base, 2624⟩ : Region).Contains p) :
    let ready := finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    (lastReturned ready).mem.read p = s.mem.read p := by
  let ready := finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  let core := lastEntry ready
  have placed := ordinaryLastDispatch caller
  have trace := placed.dispatch
  have native := placed.compression
  have effect := emitReturnResult ready native
  have stackAt : frame core = regionSlice (callMemory base s extent).frame 0 696 :=
    lastStackWindow (show core.regs.get .rsp = _ from trace.geometry.stack)
  have stateAt : (addresses core).hashRegion = regionSlice (callMemory base s extent).frame 768 64 :=
    congrArg (fun q : Val => Region.mk q 64) (trace.geometry.state.trans (callerFrameAddress s 264 (by decide)))
  have keep := keepEmissionImage caller p inside effect stackAt stateAt
    native.entry.geometry.frameValid native.entry.geometry.hashValid
  exact keep.trans (emitCoreImage caller p inside)

private theorem emitSourceAuthority {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (whereP : p = s.regs.get .rsp - 264#64)
    (j : Nat) (fits : j < 64) : canonical (p + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).readable (p + BitVec.ofNat 64 j) := by
  rw [whereP, callerFrameAddress s 264 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
  have inFrame := caller_region_contains_offset _ caller.memory.frameValid (768 + j) (by change 768 + j < 1032; omega)
  exact ⟨caller.canonical _ (.inr (.inr inFrame)), .inl (.inr (.inr (.inl inFrame)))⟩

private theorem emitTargetAuthority {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (whereP : p = s.regs.get .rsi)
    (j : Nat) (fits : j < 64) : canonical (p + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).writable (p + BitVec.ofNat 64 j) := by
  rw [whereP]
  have inDigest := caller_region_contains_offset _ caller.memory.digestValid j fits
  exact ⟨caller.canonical _ (.inr (.inl inDigest)), .inl inDigest⟩

private theorem assembleEmit {base : Val} {s out : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (pc : out.rip = base + 496#64 + 168#64)
    (live : out.ms = none) (context : out.regs.get .rbx = s.regs.get .rsp - 264#64)
    (target : out.regs.get .rbp = s.regs.get .rsi)
    (image : ∀ p : Val, (⟨base, 2624⟩ : Region).Contains p → out.mem.read p = s.mem.read p) :
    RepairedFinalAccess (base + 496#64) (logicalAuthority base s m extent) out finalEmitCode := by
  have code := codeAuthority caller final 496 (by decide +kernel)
  have text : loaded final (base + 496#64) out := fun i fit =>
    (congrArg UInt8.ofBitVec (image _ (code.code i fit).2)).trans (caller.image.finish i fit)
  exact seedSHAEmit_fromMemory ⟨pc, live, text, code,
    emitSourceAuthority caller _ context, emitTargetAuthority caller _ target⟩

private abbrev emitLengthReady (s : Cpu) (m : ByteList) :=
  finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)

private abbrev emitEntry (s : Cpu) (m : ByteList) := lastReturned (emitLengthReady s m)

private theorem emitLengthPointer {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    (emitLengthReady s m).mem.readSize .q ((emitLengthReady s m).regs.get .rbx + 64#64) = ordinaryLength m := by
  have prep := ordinaryLengthInput caller
  exact (congrArg (fun q => (emitLengthReady s m).mem.readSize .q (q + 64#64)) prep.context).trans prep.count

set_option maxRecDepth 8192 in
private theorem emitLookup0 {base : Val} {s ready : Cpu} {rights : Authority} {length : Val}
    (dispatch : FinalDigestDispatch base rights s (lengthWords ready) false)
    (native : Subcall (lastEntry ready) 1#64) (live : ready.ms = none)
    (count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = length)
    (entry : ready.regs.get .rbx = s.regs.get .rsp - 264#64) :
    (lastReturned ready).regs.get .rbx = s.regs.get .rsp - 264#64 := by
  have result := emitReturnResult ready native
  have keep : (lastReturned ready).regs.get .rbx = (lastEntry ready).regs.get .rbx := result.saved 0
  exact keep.trans ((dispatch.preserved .rbx (by simp)).trans
    ((length_keepsReg ready live length count .rbx (by decide) (by decide)).trans entry))

set_option maxRecDepth 8192 in
private theorem emitContext {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : (emitEntry s m).regs.get .rbx = s.regs.get .rsp - 264#64 := by
  have plan := ordinaryLastDispatch caller
  have shape := ordinaryLengthInput caller
  exact emitLookup0 plan.dispatch plan.compression shape.live (emitLengthPointer caller) shape.context

set_option maxRecDepth 8192 in
private theorem emitLookup1 {base : Val} {s ready : Cpu} {rights : Authority} {length : Val}
    (dispatch : FinalDigestDispatch base rights s (lengthWords ready) false)
    (native : Subcall (lastEntry ready) 1#64) (live : ready.ms = none)
    (count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = length)
    (entry : ready.regs.get .rbp = s.regs.get .rsi) :
    (lastReturned ready).regs.get .rbp = s.regs.get .rsi := by
  have result := emitReturnResult ready native
  have keep : (lastReturned ready).regs.get .rbp = (lastEntry ready).regs.get .rbp := result.saved 1
  exact keep.trans ((dispatch.preserved .rbp (by simp)).trans
    ((length_keepsReg ready live length count .rbp (by decide) (by decide)).trans entry))

set_option maxRecDepth 8192 in
private theorem emitOutput {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : (emitEntry s m).regs.get .rbp = s.regs.get .rsi := by
  have plan := ordinaryLastDispatch caller
  have shape := ordinaryLengthInput caller
  exact emitLookup1 plan.dispatch plan.compression shape.live (emitLengthPointer caller) shape.output

private theorem emitReturnPC {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : (emitEntry s m).rip = base + 496#64 + 168#64 := by
  have place := ordinaryLastDispatch caller
  exact (emitReturnResult (emitLengthReady s m) place.compression).cursor.trans place.dispatch.ret

private theorem emitReturnStack {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : (emitEntry s m).regs.get .rsp = s.regs.get .rsp - 328#64 := by
  have place := ordinaryLastDispatch caller
  have coreStack : (lastEntry (emitLengthReady s m)).regs.get .rsp = s.regs.get .rsp - 336#64 :=
    place.dispatch.geometry.stack
  exact (emitReturnResult (emitLengthReady s m) place.compression).stack.trans
    ((congrArg (· + 8#64) coreStack).trans (emitStackOffset (s.regs.get .rsp)))

private theorem emitReturnLive {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : (emitEntry s m).ms = none :=
  (emitReturnResult (emitLengthReady s m) (ordinaryLastDispatch caller).compression).live

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3700000 in
theorem ordinaryFinalEmit {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : OrdinaryEmitPlacement base (logicalAuthority base s m extent) s m := by
  have cursor := emitReturnPC caller
  have live := emitReturnLive caller
  have ctx := emitContext caller
  have dst := emitOutput caller
  have preserves := lastReturnImage caller
  have grant := assembleEmit caller cursor live ctx dst preserves
  exact ⟨grant, cursor, emitReturnStack caller, ctx, dst, live, preserves⟩

end Crypto.SHA512Blocks.X86_64.Caller
