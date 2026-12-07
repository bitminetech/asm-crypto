import Proofs.SHA512Blocks.X86OrdinaryFinalEmit

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512OneShot.X86_64 (lengthRead_effect length_keepsReg)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside return_run restored_stack_and_link restored_live restored_status)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText)

private theorem finalLinkGaps (s : Cpu) (j : Fin 8) :
    FinalPrivateGaps s (s.regs.get .rsp - 272#64 + BitVec.ofNat 64 j.val) := by
  have cancel (p a b : Val) : p + a - (p + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      p + a = a + p := by ac_rfl
      _ = (a - b + b) + p := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (p + b) := by ac_rfl
  constructor <;> simp only [BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.add_assoc, cancel] <;>
    revert j <;> decide +kernel

private abbrev restorationReady (s : Cpu) (m : ByteList) :=
  finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)

set_option maxRecDepth 8192 in
private theorem restoringLengthSelection {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (gaps : FinalPrivateGaps s p) :
    (restorationReady s m).mem.read p = (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).mem.read p := by
  let length := ordinaryLength m
  let f := arbitraryFinalEntry s length
  let ready := finalLengthSite f length
  by_cases short : tailLength m < 112
  · change (finalLengthSite f length).mem.read p = _
    rw [finalLengthSite, ordinaryTailLength caller, if_pos short]
  · have extra := ordinaryExtraFinal caller (by omega : 112 ≤ tailLength m)
    change (finalLengthSite f length).mem.read p = _
    rw [finalLengthSite, ordinaryTailLength caller, if_neg short]
    exact extra.preserves p gaps

private theorem lengthsDoNotWrite (ready : Cpu) (len root p : Val) (alive : ready.ms = none)
    (count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = len)
    (buffer : ready.regs.get .r12 = root - 192#64) (gap : 128 ≤ (p - (root - 192#64)).toNat) :
    (lengthWords ready).mem.read p = ready.mem.read p := by
  have read := lengthRead_effect ready alive len count
  have write := finalLengthStore_effect (finalLengthReady ready) read.live
  let readBase := (finalLengthReady ready).regs.get .r12
  have start : readBase = root - 192#64 := read.base.trans buffer
  have keep (n : Nat) (fit : n + 8 ≤ 128) : 8 ≤ (p - (readBase + BitVec.ofNat 64 n)).toNat := by
    rw [start]
    exact Crypto.SHA512OneShot.frameOffset p _ n 128 8 (by omega) (by omega) gap
  have eq : (lengthWords ready).mem = _ := write.memory
  exact (congrArg (fun mem : Mem => mem.read p) eq).trans
    ((store64_outside _ _ _ p (keep 120 (by decide))).trans
      ((store64_outside _ _ _ p (keep 112 (by decide))).trans (congrArg (fun mem : Mem => mem.read p) read.memory)))

private theorem restoringLengthCount {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    (restorationReady s m).mem.readSize .q ((restorationReady s m).regs.get .rbx + 64#64) = ordinaryLength m := by
  have view := ordinaryLengthInput caller
  exact (congrArg (fun q => (restorationReady s m).mem.readSize .q (q + 64#64)) view.context).trans view.count

private theorem restoringLengthStores {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (gaps : FinalPrivateGaps s p) :
    (lengthWords (restorationReady s m)).mem.read p = (restorationReady s m).mem.read p := by
  have view := ordinaryLengthInput caller
  exact lengthsDoNotWrite (restorationReady s m) (ordinaryLength m) (s.regs.get .rsp) p
    view.live (restoringLengthCount caller) view.buffer gaps.buffer

set_option maxRecDepth 8192 in
private theorem restoringCompressor {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (gaps : FinalPrivateGaps s p) :
    (lastReturned (restorationReady s m)).mem.read p = (lengthWords (restorationReady s m)).mem.read p := by
  let ready := restorationReady s m
  let length := ordinaryLength m
  have place := ordinaryLengthInput caller
  have before := ordinaryLastDispatch caller
  have count := restoringLengthCount caller
  have read := lengthRead_effect ready place.live length count
  have write := finalLengthStore_effect (finalLengthReady ready) read.live
  exact ordinaryDigestReturnKeepsByte before.dispatch before.compression write.live
    ((length_keepsReg ready place.live length count .rsp (by decide) (by decide)).trans place.stack) p gaps

private theorem digestOutside {base : Val} {s returned : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val)
    (noOutput : ¬ (callMemory base s extent).digest.Contains p)
    (grant : RepairedFinalAccess (base + 496#64) (logicalAuthority base s m extent) returned finalEmitCode)
    (live : returned.ms = none) (output : returned.regs.get .rbp = s.regs.get .rsi) :
    (run finalEmitCode returned).mem.read p = returned.mem.read p := by
  apply fragmentKeepsByte grant p
  intro a seen isWrite landed
  obtain ⟨i, fit, read | write⟩ := finalEmit_data returned live a seen
  · rw [read] at isWrite
    cases isWrite
  · rw [write] at landed
    obtain ⟨j, fits, whereAt⟩ := landed
    have here : p = s.regs.get .rsi + BitVec.ofNat 64 (8 * i + j) := by
      rw [whereAt, digestTarget, output, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact noOutput (here ▸ caller_region_contains_offset _ caller.memory.digestValid _
      (by change j < 8 at fits; change i < 8 at fit; change 8 * i + j < 64; omega))

set_option maxRecDepth 8192 in
private theorem restoringDigest {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (noOutput : ¬ (callMemory base s extent).digest.Contains p) :
    (finalEmitted (restorationReady s m)).mem.read p = (lastReturned (restorationReady s m)).mem.read p := by
  have out := ordinaryFinalEmit caller
  exact digestOutside caller p noOutput out.emit out.live out.target

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ordinaryFinalKeepsByte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (p : Val) (gaps : FinalPrivateGaps s p)
    (noOutput : ¬ (callMemory base s extent).digest.Contains p) :
    let f := arbitraryFinalEntry s (ordinaryLength m)
    (finalEmitted (finalLengthSite f (ordinaryLength m))).mem.read p = f.mem.read p := by
  exact (restoringDigest caller p noOutput).trans
    ((restoringCompressor caller p gaps).trans ((restoringLengthStores caller p gaps).trans
      ((restoringLengthSelection caller p gaps).trans (ordinarySelectedKeepsByte caller p gaps.save gaps.buffer))))

set_option maxRecDepth 8192 in
private theorem finalLinkAtEntry {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    (arbitraryFinalEntry s (ordinaryLength m)).mem.readSize .q (s.regs.get .rsp - 272#64) = base + 53#64 := by
  let f := arbitraryFinalEntry s (ordinaryLength m)
  let site := arbitraryFinalSite s (ordinaryLength m)
  have placed := ordinaryFinalDispatch caller
  have linked := seedCall_replays Crypto.SHA512CallerRebindImage.X86_64.entry base
    (logicalAuthority base s m extent) site 48 443#64 (by decide) wrapperDispatches.2.2 placed.call
  have word : f.mem.readSize .q (f.regs.get .rsp) = site.rip + 5#64 := linked.returnWord
  have loc : site.rip + 5#64 = base + 53#64 := by
    rw [placed.call.site, BitVec.add_assoc]
    rfl
  have atSlot : f.regs.get .rsp = s.regs.get .rsp - 272#64 := placed.stack
  exact (congrArg (f.mem.readSize .q) atSlot).symm.trans (word.trans loc)

set_option maxRecDepth 8192 in
private theorem finalLinkBytePreserved {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (j : Nat) (fits : j < 8) :
    let p := s.regs.get .rsp - 272#64 + BitVec.ofNat 64 j
    (finalEmitted (restorationReady s m)).mem.read p =
      (arbitraryFinalEntry s (ordinaryLength m)).mem.read p := by
  let p := s.regs.get .rsp - 272#64 + BitVec.ofNat 64 j
  have slot : (callMemory base s extent).frame.Contains p := by
    unfold p
    rw [callerFrameAddress s 272 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.memory.frameValid (760 + j) (by change 760 + j < 1032; omega)
  exact ordinaryFinalKeepsByte caller p (finalLinkGaps s ⟨j, fits⟩)
    (fun hit => caller.memory.digestFrame p ⟨hit, slot⟩)

private theorem keepLinkWord (after before : Mem) (p result : Val)
    (byte : ∀ j < 8, after.read (p + BitVec.ofNat 64 j) = before.read (p + BitVec.ofNat 64 j))
    (word : before.readSize .q p = result) : after.readSize .q p = result :=
  (Mem.readN_congr _ _ _ 8 byte).trans word

set_option maxRecDepth 8192 in
theorem ordinaryFinalReturnWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    let f := arbitraryFinalEntry s (ordinaryLength m)
    (finalEmitted (finalLengthSite f (ordinaryLength m))).mem.readSize .q (s.regs.get .rsp - 272#64) = base + 53#64 :=
  keepLinkWord (finalEmitted (restorationReady s m)).mem (arbitraryFinalEntry s (ordinaryLength m)).mem
    (s.regs.get .rsp - 272#64) (base + 53#64) (finalLinkBytePreserved caller) (finalLinkAtEntry caller)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem readyFinalRestore (e : Cpu)
    (alive : (step zeroStatus e).ms = none)
    (ok : canonical ((step zeroStatus e).mem.readSize .q
      ((step zeroStatus e).regs.get .rsp + 8#64 + 48#64)) = true) :
    run finalRestoreCode e = Crypto.HMACSHA256.X86_64.restoredState (step zeroStatus e) 8#64 4 := by
  have ops : finalRestoreCode = zeroStatus :: Crypto.HMACSHA256.X86_64.returnCode 8#64 4 := rfl
  rw [ops]
  exact return_run (step zeroStatus e) 8#64 4 alive ok

private theorem restoreReading {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (pointer : Val)
    (slot : pointer + 8#64 = s.regs.get .rsp - 320#64) (j : Nat) (fit : j < 56) :
    canonical (pointer + 8#64 + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).readable (pointer + 8#64 + BitVec.ofNat 64 j) := by
  rw [slot, callerFrameAddress s 320 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := caller_region_contains_offset _ caller.memory.frameValid (712 + j) (by change 712 + j < 1032; omega)
  exact ⟨caller.canonical _ (.inr (.inr h)), .inl (.inr (.inr (.inl h)))⟩

private theorem finalStackSlot (sp : Val) : sp - 328#64 + 8#64 = sp - 320#64 := by
  rw [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, show -(328#64) + 8#64 = -(320#64) from by decide +kernel]
  exact (BitVec.sub_eq_add_neg sp 320#64).symm

structure OrdinaryFinalReturn (base : Val) (rights : Authority) (s : Cpu) (m : ByteList) : Prop where
  placement : FinalPlacement (base + 496#64) rights (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  pc : (finalDone (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).rip = base + 53#64
  stack : (finalDone (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).regs.get .rsp =
    s.regs.get .rsp - 264#64
  live : (finalDone (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).ms = none
  status : (finalDone (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).regs.get .rax = 0#64
  memory : (finalDone (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)).mem =
    (finalEmitted (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).mem
  restorePC : (finalEmitted (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).rip =
    base + 496#64 + 255#64
  restoreSP : (finalEmitted (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).regs.get .rsp =
    s.regs.get .rsp - 328#64
  restoreLive : (finalEmitted (finalLengthSite (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m))).ms = none

private abbrev restoringState (s : Cpu) (m : ByteList) := finalEmitted (restorationReady s m)

private structure FinalRestoreInput (base : Val) (rights : Authority) (s e : Cpu) : Prop where
  placement : RepairedFinalAccess (base + 496#64) rights e finalRestoreCode
  pc : e.rip = base + 496#64 + 255#64
  stack : e.regs.get .rsp = s.regs.get .rsp - 328#64
  live : e.ms = none
  link : e.mem.readSize .q (e.regs.get .rsp + 8#64 + 48#64) = base + 53#64
  canonicalLink : canonical (e.mem.readSize .q (e.regs.get .rsp + 8#64 + 48#64)) = true

private structure FinalRestoreResult (base : Val) (s e done : Cpu) : Prop where
  pc : done.rip = base + 53#64
  stack : done.regs.get .rsp = s.regs.get .rsp - 264#64
  live : done.ms = none
  status : done.regs.get .rax = 0#64
  memory : done.mem = e.mem

private theorem digestAddress_atFrame (last root frame : Val) (i j : Fin 8)
    (source : last = root - 264#64) (floor : root - 264#64 = frame + 768#64) :
    last + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      frame + BitVec.ofNat 64 (768 + (8 * i.val + j.val)) := by
  rw [source, floor, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]

private theorem restoreGapGeometry {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (last : Cpu)
    (source : last.regs.get .rbx = s.regs.get .rsp - 264#64)
    (target : last.regs.get .rbp = (callMemory base s extent).digest.base) (i j : Fin 8) :
    64 ≤ (digestAddress last i.val + BitVec.ofNat 64 j.val - last.regs.get .rbp).toNat := by
  let address := digestAddress last i.val + BitVec.ofNat 64 j.val
  have frame := callerFrameAddress s 264 (by decide)
  have addressEq := digestAddress_atFrame (last.regs.get .rbx) (s.regs.get .rsp)
    (callMemory base s extent).frame.base i j source frame
  have inFrame : (callMemory base s extent).frame.Contains address :=
    (congrArg (callMemory base s extent).frame.Contains addressEq).mpr
      (caller_region_contains_offset _ caller.memory.frameValid _ (by
        change 768 + (8 * i.val + j.val) < 1032
        have := i.isLt
        have := j.isLt
        omega))
  have gap := caller_outside_delta (callMemory base s extent).digest caller.memory.digestValid
    address (fun hit => caller.memory.digestFrame _ ⟨hit, inFrame⟩)
  exact Eq.mpr (congrArg (fun p : Val => 64 ≤ (address - p).toNat) target) gap

set_option maxRecDepth 8192 in
theorem ordinaryDigestSourceGap {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (i j : Fin 8) :
    64 ≤ (digestAddress (lastReturned (restorationReady s m)) i.val +
      BitVec.ofNat 64 j.val - (lastReturned (restorationReady s m)).regs.get .rbp).toNat :=
  let out := ordinaryFinalEmit caller
  restoreGapGeometry caller (lastReturned (restorationReady s m)) out.state out.target i j

private theorem returnSlotAt (e : Cpu) (root : Val) (sp : e.regs.get .rsp = root - 328#64) :
    e.regs.get .rsp + 8#64 + 48#64 = root - 272#64 := by
  rw [sp]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem emitRestorePC (last : Cpu) (base : Val) (live : last.ms = none)
    (pc : last.rip = base + 168#64) : (run finalEmitCode last).rip = base + 255#64 :=
  (finalEmit_pc last live).trans ((congrArg (· + 87#64) pc).trans (BitVec.add_assoc _ _ _))

private theorem emitRestoreStack (last : Cpu) (root : Val) (live : last.ms = none)
    (sp : last.regs.get .rsp = root - 328#64)
    (separate : ∀ i j : Fin 8, 64 ≤ (digestAddress last i.val + BitVec.ofNat 64 j.val - last.regs.get .rbp).toNat) :
    (run finalEmitCode last).regs.get .rsp = root - 328#64 :=
  (finalEmit_effect last live separate).stack.trans sp

private theorem restoreLink {base : Val} {s e : Cpu} (stack : e.regs.get .rsp = s.regs.get .rsp - 328#64)
    (saved : e.mem.readSize .q (s.regs.get .rsp - 272#64) = base + 53#64) :
    e.mem.readSize .q (e.regs.get .rsp + 8#64 + 48#64) = base + 53#64 :=
  (congrArg (e.mem.readSize .q) (returnSlotAt e (s.regs.get .rsp) stack)).trans saved

private theorem restoreLinkCanonical {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : canonical (base + 53#64) = true := by
  simpa only [BitVec.add_zero] using
    ((codeAuthority caller Crypto.SHA512CallerRebindImage.X86_64.entry 0 (by decide +kernel)).code 53 (by decide +kernel)).1

private theorem restorePlacementAt {base : Val} {rights : Authority} {s e : Cpu}
    (text : loaded final (base + 496#64) e)
    (code : Crypto.Poly1305.X86_64.CodeAuthority final (base + 496#64) rights)
    (ip : e.rip = base + 496#64 + 255#64) (live : e.ms = none)
    (link : e.mem.readSize .q (e.regs.get .rsp + 8#64 + 48#64) = base + 53#64)
    (linkCanonical : canonical (base + 53#64) = true)
    (rsp : e.regs.get .rsp = s.regs.get .rsp - 328#64)
    (readable : ∀ j < 56, canonical (e.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) = true ∧
      rights.readable (e.regs.get .rsp + 8#64 + BitVec.ofNat 64 j)) :
    FinalRestoreInput base rights s e := by
  have canon := (congrArg canonical link).trans linkCanonical
  have grants := zeroStatusReturnGrants e rights 8#64 4 live canon readable
  exact ⟨fragmentPlacement_fromText (off := 255) (by decide +kernel) ip text code grants.1 grants.2,
    ip, rsp, live, link, canon⟩

set_option maxRecDepth 8192 in
private theorem beforeRestoreText {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth)
    (out : OrdinaryEmitPlacement base (logicalAuthority base s m extent) s m) :
    loaded final (base + 496#64) (restoringState s m) := by
  let code := codeAuthority caller final 496 (by decide +kernel)
  have text : loaded final (base + 496#64) (lastReturned (restorationReady s m)) := fun i fit =>
    (congrArg UInt8.ofBitVec (out.image _ (code.code i fit).2)).trans (caller.image.finish i fit)
  exact fragment_keepsOtherText out.emit code text

private theorem ordinaryRestorePC {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    (restoringState s m).rip = base + 496#64 + 255#64 :=
  let out := ordinaryFinalEmit caller
  emitRestorePC (lastReturned (restorationReady s m)) (base + 496#64) out.live out.pc

private theorem ordinaryRestoreStack {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    (restoringState s m).regs.get .rsp = s.regs.get .rsp - 328#64 :=
  let out := ordinaryFinalEmit caller
  emitRestoreStack (lastReturned (restorationReady s m)) (s.regs.get .rsp) out.live out.frame
    (ordinaryDigestSourceGap caller)

private theorem ordinaryRestoreLive {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : (restoringState s m).ms = none :=
  finalEmit_live (lastReturned (restorationReady s m)) (ordinaryFinalEmit caller).live

private theorem ordinaryRestoreReadable {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (j : Nat) (fit : j < 56) :
    canonical ((restoringState s m).regs.get .rsp + 8#64 + BitVec.ofNat 64 j) = true ∧
      (logicalAuthority base s m extent).readable ((restoringState s m).regs.get .rsp + 8#64 + BitVec.ofNat 64 j) :=
  restoreReading caller ((restoringState s m).regs.get .rsp)
    ((congrArg (fun sp : Val => sp + 8#64) (ordinaryRestoreStack caller)).trans
      (finalStackSlot (s.regs.get .rsp))) j fit

private theorem ordinaryRestoreLink {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    let e := restoringState s m
    e.mem.readSize .q (e.regs.get .rsp + 8#64 + 48#64) = base + 53#64 :=
  @restoreLink base s (restoringState s m) (ordinaryRestoreStack caller) (ordinaryFinalReturnWord caller)

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3700000 in
private theorem ordinaryRestoreInput {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    FinalRestoreInput base (logicalAuthority base s m extent) s (restoringState s m) :=
  @restorePlacementAt base (logicalAuthority base s m extent) s (restoringState s m)
    (beforeRestoreText caller (ordinaryFinalEmit caller)) (codeAuthority caller final 496 (by decide +kernel))
    (ordinaryRestorePC caller) (ordinaryRestoreLive caller) (ordinaryRestoreLink caller)
    (restoreLinkCanonical caller) (ordinaryRestoreStack caller) (ordinaryRestoreReadable caller)

set_option maxRecDepth 8192 in
private theorem finishRestore {base : Val} {rights : Authority} {s e : Cpu}
    (h : FinalRestoreInput base rights s e) : FinalRestoreResult base s e (run finalRestoreCode e) := by
  let status := step zeroStatus e
  have statusFx := statusView e h.live
  have statusLink : status.mem.readSize .q (status.regs.get .rsp + 8#64 + 48#64) = base + 53#64 := by
    rw [show status.mem = _ from statusFx.2.2.1, show status.regs.get .rsp = _ from statusFx.2.1]
    exact h.link
  have statusCanon : canonical (status.mem.readSize .q (status.regs.get .rsp + 8#64 + 48#64)) = true :=
    (congrArg canonical (statusLink.trans h.link.symm)).trans h.canonicalLink
  have finish := readyFinalRestore e statusFx.1 statusCanon
  have ret := restored_stack_and_link status 8#64 4
  refine ⟨(congrArg Cpu.rip finish).trans (ret.2.1.trans statusLink), ?_,
    (congrArg Cpu.ms finish).trans ((restored_live _ _ _).trans statusFx.1),
    (congrArg (fun t : Cpu => t.regs.get .rax) finish).trans ((restored_status _ _ _).trans statusFx.2.2.2),
    (congrArg Cpu.mem finish).trans (ret.2.2.trans statusFx.2.2.1)⟩
  rw [finish, ret.1, show status.regs.get .rsp = _ from statusFx.2.1, h.stack]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem ordinaryFinalReturn {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) : OrdinaryFinalReturn base (logicalAuthority base s m extent) s m := by
  have out := ordinaryFinalEmit caller
  have dispatch := ordinaryLastDispatch caller
  have prepared := ordinaryRestoreInput caller
  have done := finishRestore prepared
  exact ⟨⟨(ordinarySelected caller).placement, fun extra => (ordinaryExtraFinal caller ((ordinaryTailLength caller) ▸ extra)).placement,
    dispatch.length, dispatch.dispatch.buffers, dispatch.dispatch.countArgs, dispatch.dispatch.call,
    dispatch.compression, out.emit, prepared.placement⟩,
    done.pc, done.stack, done.live, done.status, done.memory, prepared.pc, prepared.stack, prepared.live⟩

end Crypto.SHA512Blocks.X86_64.Caller
