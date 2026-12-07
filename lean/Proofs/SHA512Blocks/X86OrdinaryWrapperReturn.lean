import Proofs.SHA512Blocks.X86OrdinaryFinalRestoration
import Proofs.SHA512OneShot.FrameOffsets

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (savedReg)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512OneShot (frameOffset)
open Crypto.SHA512CallerRebindImage.X86_64 (entry)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (return_run restoredState restored_stack_and_link restored_live restored_status restored_register savedOffset)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText)

private theorem finalGapsOutside (s : Cpu) (p : Val)
    (outside : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) : FinalPrivateGaps s p := by
  have away (n width : Nat) (fit : n ≤ 1032) (widthFits : width ≤ n) :
      width ≤ (p - (s.regs.get .rsp - BitVec.ofNat 64 n)).toNat := by
    rw [callerFrameAddress s n fit]
    exact frameOffset p (s.regs.get .rsp - 1032#64) (1032 - n) 1032 width (by omega) (by omega) outside
  exact ⟨away 336 8 (by decide) (by decide), away 328 8 (by decide) (by decide),
    away 320 48 (by decide) (by decide), away 1032 696 (by decide) (by decide),
    away 264 64 (by decide) (by decide), away 192 128 (by decide) (by decide)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryFinalizedOutside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val)
    (outside : ¬ (callMemory base s extent).frame.Contains p)
    (notDigest : ¬ (callMemory base s extent).digest.Contains p) :
    (arbitraryFinalized s (ordinaryLength m)).mem.read p = s.mem.read p := by
  let n := ordinaryLength m
  let f := arbitraryFinalEntry s n
  let prev := arbitraryUpdated s n
  have tailEq : prev = tailReturned (afterBlocks (updateEntry s)) (tailLength m) :=
    congrArg (tailReturned (afterBlocks (updateEntry s))) (ordinaryTailLength caller)
  have writable : ¬ (logicalAuthority base s m extent).writable p := by
    rintro (out | frame)
    · exact notDigest out
    · exact outside frame
  have gaps := finalGapsOutside s p (caller_outside_delta _ caller.memory.frameValid p outside)
  have final := ordinaryFinalReturn caller
  have front := ordinaryFinalDispatch caller
  have earlier := (congrArg (fun t : Cpu => t.mem.read p) tailEq).trans
    (ordinaryUpdateOutside caller p outside writable)
  exact (congrArg (fun mem : Mem => mem.read p) final.memory).trans
    ((ordinaryFinalKeepsByte caller p gaps notDigest).trans
      ((callReadOnly front.call p writable).trans
        ((pathKeepsByte (MachineSeedPath.fragment front.args) p writable).trans earlier)))

private theorem wrapperStackSlot (sp : Val) : sp - 264#64 + 216#64 = sp - 48#64 := by
  rw [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, show -(264#64) + 216#64 = -(48#64) from by decide +kernel]
  exact (BitVec.sub_eq_add_neg sp 48#64).symm

set_option maxRecDepth 8192 in
private theorem readyWrapperRestore (e : Cpu) (alive : (step zeroStatus e).ms = none)
    (link : canonical ((step zeroStatus e).mem.readSize .q
      ((step zeroStatus e).regs.get .rsp + 216#64 + 48#64)) = true) :
    run wrapperRestore e = restoredState (step zeroStatus e) 216#64 7 := by
  have ops : wrapperRestore = zeroStatus :: Crypto.HMACSHA256.X86_64.returnCode 216#64 7 := rfl
  rw [ops]
  exact return_run (step zeroStatus e) 216#64 7 alive link

structure OrdinaryWrapperReturn (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  restore : WrapperAccess base rights (arbitraryFinalized s (ordinaryLength m)) wrapperRestore
  path : RepairedWrapper base rights s (ordinaryLength m)
  pc : (arbitraryDone s (ordinaryLength m)).rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : (arbitraryDone s (ordinaryLength m)).regs.get .rsp = s.regs.get .rsp + 8#64
  status : (arbitraryDone s (ordinaryLength m)).regs.get .rax = 0#64
  live : (arbitraryDone s (ordinaryLength m)).ms = none
  memory : (arbitraryDone s (ordinaryLength m)).mem = (arbitraryFinalized s (ordinaryLength m)).mem
  savedWords : ∀ i : Fin 6, (arbitraryDone s (ordinaryLength m)).regs.get (savedReg i) =
    (arbitraryFinalized s (ordinaryLength m)).mem.readSize .q
      (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i))

private abbrev wrapperBeforeReturn (s : Cpu) (m : ByteList) :=
  arbitraryFinalized s (ordinaryLength m)

private theorem wrapperSavedBase (s before : Cpu) (stack : before.regs.get .rsp = s.regs.get .rsp - 264#64) :
    before.regs.get .rsp + 216#64 = s.regs.get .rsp - 48#64 :=
  (congrArg (fun sp : Val => sp + 216#64) stack).trans (wrapperStackSlot (s.regs.get .rsp))

private theorem wrapperLinkAddress (s before : Cpu)
    (stack : before.regs.get .rsp = s.regs.get .rsp - 264#64) :
    before.regs.get .rsp + 216#64 + 48#64 = s.regs.get .rsp :=
  (congrArg (· + 48#64) (wrapperSavedBase s before stack)).trans (BitVec.sub_add_cancel _ _)

private theorem wrapperRootLink {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    (wrapperBeforeReturn s m).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let p := s.regs.get .rsp + BitVec.ofNat 64 j
  have h : (returnRegion s).Contains p := caller_region_contains_offset _ caller.linkValid j fit
  exact ordinaryFinalizedOutside caller p (fun here => caller.linkFrame p ⟨h, here⟩)
    (fun here => caller.linkDigest p ⟨h, here⟩)

private theorem wrapperRestoreRead {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (j : Nat) (fit : j < 56) :
    canonical (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).readable (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := by
  by_cases low : j < 48
  · rw [callerFrameAddress s 48 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := caller_region_contains_offset _ caller.memory.frameValid (984 + j) (by change 984+j < 1032; omega)
    exact ⟨caller.canonical _ (.inr (.inr h)), .inl (.inr (.inr (.inl h)))⟩
  · have address : s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j =
        s.regs.get .rsp + BitVec.ofNat 64 (j - 48) := by
      conv => lhs; rw [show j = 48 + (j - 48) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [show BitVec.ofNat 64 48 = 48#64 from rfl, BitVec.sub_add_cancel]
    rw [address]
    have h := caller_region_contains_offset _ caller.linkValid (j - 48) (by change j - 48 < 8; omega)
    exact ⟨caller.canonical _ (.inl (.inr h)), .inr h⟩

private def wrapperAuthority {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    Crypto.Poly1305.X86_64.CodeAuthority entry base (logicalAuthority base s m extent) := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    codeAuthority caller entry 0 (by decide +kernel)

private theorem wrapperRestoreText {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : loaded entry base (wrapperBeforeReturn s m) := by
  intro i fit
  have inside := ((wrapperAuthority caller).code i fit).2
  exact (congrArg UInt8.ofBitVec (ordinaryFinalizedOutside caller _
    (fun atFrame => caller.memory.frameImage _ ⟨atFrame, inside⟩)
    (fun atDigest => caller.memory.digestImage _ ⟨atDigest, inside⟩))).trans (caller.image.wrapper i fit)

private theorem wrapperRestoreLink {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    let before := wrapperBeforeReturn s m
    before.mem.readSize .q (before.regs.get .rsp + 216#64 + 48#64) = s.mem.readSize .q (s.regs.get .rsp) :=
  (congrArg ((wrapperBeforeReturn s m).mem.readSize .q)
    (wrapperLinkAddress s (wrapperBeforeReturn s m) (ordinaryFinalReturn caller).stack)).trans (wrapperRootLink caller)

private theorem wrapperRestorePlacement {base : Val} {s before : Cpu} {rights : Authority}
    (pc : before.rip = base + 53#64) (live : before.ms = none)
    (ok : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (code : Crypto.Poly1305.X86_64.CodeAuthority entry base rights) (text : loaded entry base before)
    (link : before.mem.readSize .q (before.regs.get .rsp + 216#64 + 48#64) = s.mem.readSize .q (s.regs.get .rsp))
    (stack : before.regs.get .rsp = s.regs.get .rsp - 264#64)
    (read : ∀ j < 56, canonical (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) = true ∧
      rights.readable (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j)) :
    WrapperAccess base rights before wrapperRestore := by
  have slot := wrapperSavedBase s before stack
  have grants := zeroStatusReturnGrants before rights 216#64 7 live ((congrArg canonical link).trans ok)
    (fun j fit => Eq.mpr (congrArg (fun p : Val => canonical (p + BitVec.ofNat 64 j) = true ∧
      rights.readable (p + BitVec.ofNat 64 j)) slot) (read j fit))
  exact fragmentPlacement_fromText (off := 53) (by decide +kernel) pc text code grants.1 grants.2

private theorem wrapperRestoreFromCaller {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    WrapperAccess base (logicalAuthority base s m extent) (wrapperBeforeReturn s m) wrapperRestore :=
  let finish := ordinaryFinalReturn caller
  @wrapperRestorePlacement base s (wrapperBeforeReturn s m) (logicalAuthority base s m extent)
    finish.pc finish.live caller.linkCanonical (wrapperAuthority caller) (wrapperRestoreText caller)
    (wrapperRestoreLink caller) finish.stack (wrapperRestoreRead caller)

private structure WrapperRestoreResult (s before out : Cpu) : Prop where
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  memory : out.mem = before.mem
  savedWords : ∀ i : Fin 6, out.regs.get (savedReg i) = before.mem.readSize .q
    (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i))

set_option maxRecDepth 8192 in
private theorem wrapperRestoreEffect (s before : Cpu)
    (stack : before.regs.get .rsp = s.regs.get .rsp - 264#64) (live : before.ms = none)
    (link : before.mem.readSize .q (before.regs.get .rsp + 216#64 + 48#64) = s.mem.readSize .q (s.regs.get .rsp))
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    WrapperRestoreResult s before (run wrapperRestore before) := by
  let status := step zeroStatus before
  have savedBase := wrapperSavedBase s before stack
  have linkAddr := wrapperLinkAddress s before stack
  have effect := statusView before live
  have addr : status.mem.readSize .q (status.regs.get .rsp + 216#64 + 48#64) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [show status.mem = _ from effect.2.2.1, show status.regs.get .rsp = _ from effect.2.1]
    exact link
  have endState := readyWrapperRestore before effect.1 ((congrArg canonical addr).trans canonicalLink)
  have result := restored_stack_and_link status 216#64 7
  have savedWords (i : Fin 6) : (run wrapperRestore before).regs.get (savedReg i) = before.mem.readSize .q
      (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i)) := by
    have addr : status.regs.get .rsp + 216#64 = s.regs.get .rsp - 48#64 :=
      (congrArg (· + 216#64) effect.2.1).trans savedBase
    exact (congrArg (fun u : Cpu => u.regs.get (savedReg i)) endState).trans
      ((restored_register status 216#64 7 i).trans
        ((congrArg (fun p : Val => status.mem.readSize .q (p + BitVec.ofNat 64 (savedOffset i))) addr).trans
          (congrArg (fun mem : Mem => mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i)))
            effect.2.2.1)))
  refine ⟨(congrArg Cpu.rip endState).trans (result.2.1.trans addr), ?_,
    (congrArg (fun t : Cpu => t.regs.get .rax) endState).trans ((restored_status _ _ _).trans effect.2.2.2),
    (congrArg Cpu.ms endState).trans ((restored_live _ _ _).trans effect.1),
    (congrArg Cpu.mem endState).trans (result.2.2.trans effect.2.2.1), savedWords⟩
  rw [endState, result.1, show status.regs.get .rsp = _ from effect.2.1, show 56#64 = 48#64 + 8#64 from rfl,
    ← BitVec.add_assoc _ 48#64 8#64, linkAddr]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
private theorem ordinaryRepairedWrapper {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth)
    (restore : WrapperAccess base (logicalAuthority base s m extent) (wrapperBeforeReturn s m) wrapperRestore) :
    RepairedWrapper base (logicalAuthority base s m extent) s (ordinaryLength m) := by
  let length := ordinaryLength m
  let rights := logicalAuthority base s m extent
  have finish := ordinaryFinalReturn caller
  have ready := ordinaryInit_replays caller
  have update := ordinaryUpdateEntry caller
  have finalCall := ordinaryFinalDispatch caller
  have native := ordinaryUpdate_replays caller
  have blocks : RepairedUpdate (base + 176#64) rights (updateEntry s) (length.toNat % 128) :=
    (ordinaryTailLength caller).symm ▸ native
  have call := machineSeedCall_replays seedDecode entry base rights _ 48 443#64
    (by decide) wrapperDispatches.2.2 finalCall.call
  exact ⟨ready.start, ready.call, ready.init, MachineSeedPath.fragment update.args, update.target,
    blocks, MachineSeedPath.fragment finalCall.args, call, final_replays finish.placement,
    MachineSeedPath.fragment restore⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem ordinaryWrapperReturn {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : OrdinaryWrapperReturn base (logicalAuthority base s m extent) s m := by
  have restore := wrapperRestoreFromCaller caller
  have finish := ordinaryFinalReturn caller
  have out := wrapperRestoreEffect s (wrapperBeforeReturn s m) finish.stack finish.live (wrapperRestoreLink caller) caller.linkCanonical
  exact ⟨restore, ordinaryRepairedWrapper caller restore, out.pc, out.stack, out.status, out.live, out.memory, out.savedWords⟩

end Crypto.SHA512Blocks.X86_64.Caller
