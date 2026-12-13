import Proofs.Ed25519Verify.ARM64HashAdmission
import Proofs.Ed25519Verify.ARM64ChildCursor
import Proofs.Ed25519Verify.ARM64ScheduleOffset

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion_valid)
open Crypto.Ed25519.Sign.ARM64 (Schedule scheduled_hash_pair liftSchedule)
open Crypto.Ed25519.Hash.ARM64 (LinkProfile ClosingCall HashPublic ScheduledResult openingFrame
  countRegion prefixRegion linkedProgram shaRegion hashScope)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure HashReady (profile : LinkProfile) (base : BitVec 64) (scope : BorrowScope) (root entry : State) where
  call : ClosingCall profile (hashBase base)
  cpu : call.cpu = entry
  words : call.words = 8
  ownsRead : ∀ p, (hashScope call).protected p → scope.protected p
  ownsWrite : ∀ p, (hashScope call).exclusive p → scope.exclusive p
  privateWrites : ∀ p, (hashScope call).exclusive p → (workArea root.sp).Contains p
  destination : entry.readReg64 .x3 = entry.sp + 384#64
  link : entry.readReg64 .lr = base + 164#64

structure HashReadScope (profile : LinkProfile) (base : BitVec 64) (scope : BorrowScope)
    (entry : State) (extent : Nat) : Prop where
  count : ∀ p, (countRegion entry).Contains p → scope.protected p
  message : ∀ p, (⟨entry.readReg64 .x2, extent⟩ : Region).Contains p → scope.protected p
  wrapper : ∀ p, (⟨hashBase base, (linkedProgram profile (hashBase base)).code.length⟩ : Region).Contains p →
    scope.protected p
  sha : ∀ p, (shaRegion profile (hashBase base)).Contains p → scope.protected p

set_option maxRecDepth 12000 in
def hashReady {profile base scope root entry bytes message extent text}
    (cursor : RootCursor base scope root entry 576) (q : PreludeInput base scope root text)
    (args : HashOperands entry root.sp) (prefixData : PrefixAt entry bytes)
    (count : HashCount entry root.sp)
    (input : Crypto.Ed25519.Sign.ARM64.HashMessage entry.mem (entry.readReg64 .x2) (root.sp - 128#64) message extent)
    (linked : Crypto.Ed25519.Sign.ARM64.HashLink profile (hashBase base) (root.sp - 128#64) entry.mem)
    (footprint : HashReadScope profile base scope entry extent)
    (link : entry.readReg64 .lr = base + 164#64) :
    HashReady profile base scope root entry := by
  let call := hash_admit cursor.pc cursor.live args prefixData count input linked
  have frame : regionSlice (localFrame root.sp) 128 1088 = openingFrame entry :=
    childSlice args.depth (n := 1088) (by decide)
  have prefixEq : regionSlice (localFrame root.sp) 1664 64 = prefixRegion entry 8 := by
    have start := rootSlice args.depth 448 64
    rw [start, prefixRegion, args.prefixData]
    rfl
  have digestEq : regionSlice (localFrame root.sp) 1600 64 = (⟨entry.readReg64 .x3, 64⟩ : Region) := by
    rw [rootSlice args.depth 384 64, args.digest]
    rfl
  have stackOwned {offset width : Nat} (fit : offset + width ≤ 1920) (p : BitVec 64)
      (hit : (regionSlice (localFrame root.sp) offset width).Contains p) : scope.exclusive p :=
    q.privateStack p ((cursor.stack.slice offset width fit).2.1 p hit)
  have work {offset width : Nat} (fit : offset + width ≤ 1824) (p : BitVec 64)
      (hit : (regionSlice (localFrame root.sp) offset width).Contains p) : (workArea root.sp).Contains p := by
    apply regionSlice_inside _ offset width (cursor.stack.slice 0 1824 (by decide)).1 fit p
    simpa [workArea, regionSlice] using hit
  have exclusive (p : BitVec 64) : (hashScope call).exclusive p → scope.exclusive p := by
    rintro (readFrame | writeDigest)
    · exact stackOwned (by decide) p (frame ▸ readFrame)
    · exact stackOwned (by decide) p (digestEq ▸ writeDigest)
  refine ⟨call, rfl, rfl, ?_, exclusive, ?_, args.digest, link⟩
  · intro p hit
    rcases hit with (pre | cnt | msg | wrapper | sha) | own
    · exact .inr (stackOwned (by decide) p (prefixEq ▸ pre))
    · exact footprint.count p cnt
    · exact footprint.message p msg
    · exact footprint.wrapper p wrapper
    · exact footprint.sha p sha
    · exact .inr (exclusive p own)
  · intro p hit
    rcases hit with scratch | digest
    · exact work (by decide) p (frame ▸ scratch)
    · exact work (by decide) p (digestEq ▸ digest)

set_option maxRecDepth 14000 in
theorem HashReady.pair {profile base scopeL scopeR rootL rootR entryL entryR text}
    (l : HashReady profile base scopeL rootL entryL) (r : HashReady profile base scopeR rootR entryR)
    (lc : RootCursor base scopeL rootL entryL 576) (rc : RootCursor base scopeR rootR entryR 576)
    (q : PreludeInput base scopeL rootL text) (p : PreludeInput base scopeR rootR text)
    (agree : HashPublic l.call r.call)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ a b events, Schedule envL tickL ⟨entryL, fpcrL⟩ events ⟨a, fpcrL⟩ ∧
      Schedule envR tickR ⟨entryR, fpcrR⟩ events ⟨b, fpcrR⟩ ∧
      RootCursor base scopeL rootL a 164 ∧ RootCursor base scopeR rootR b 164 ∧
      ScheduledResult l.call a ∧ ScheduledResult r.call b ∧
      (∀ p, scopeL.protected p → ¬(hashScope l.call).exclusive p → a.mem.cells p = entryL.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(hashScope r.call).exclusive p → b.mem.cells p = entryR.mem.cells p) ∧
      events.length ≤ 18000 * l.call.message.bytes.size + 1221171 := by
  obtain ⟨a, b, ev, left, right, cost, la, rb, lp, rp, lx, rx⟩ :=
    scheduled_hash_pair l.call r.call agree l.ownsRead r.ownsRead l.ownsWrite r.ownsWrite
      (shifted envL tickL) (shifted envR tickR) 0
  have lrun : Schedule envL tickL ⟨entryL, fpcrL⟩ ev ⟨a, fpcrL⟩ :=
    l.cpu ▸ Schedule.unshift_zero envL tickL (Schedule.ofChild (left fpcrL) lx)
  have rrun : Schedule envR tickR ⟨entryR, fpcrR⟩ ev ⟨b, fpcrR⟩ :=
    r.cpu ▸ Schedule.unshift_zero envR tickR (Schedule.ofChild (right fpcrR) rx)
  have close {scope : BorrowScope} {root entry out : State}
      {ev : List InstructionObservation} {tick fpcr} {env : BorrowEnvironment scope (fun _ => True)}
      (h : HashReady profile base scope root entry) (cur : RootCursor base scope root entry 576)
      (ad : PreludeInput base scope root text) (run : Schedule env tick ⟨entry, fpcr⟩ ev ⟨out, fpcr⟩)
      (res : ScheduledResult h.call out)
      (frame : ∀ p, scope.protected p → ¬(hashScope h.call).exclusive p →
        out.mem.cells p = h.call.cpu.mem.cells p) :
      RootCursor base scope root out 164 := by
    have kept : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val) :=
      h.cpu ▸ res.abi.saved
    exact cur.advance ad run (res.abi.returnPC.trans ((congrArg (·.readReg64 .lr) h.cpu).trans h.link))
      res.abi.live (h.cpu ▸ res.abi.stack) ⟨kept 2, kept 3, kept 4, kept 5⟩
      ⟨h.cpu ▸ res.x18, h.cpu ▸ res.vectors, h.cpu ▸ res.fpsr, h.cpu ▸ res.threadPointer⟩
      (fun p owned outOfWork => (frame p owned (fun hit => outOfWork (h.privateWrites p hit))).trans
        (congrArg (fun s : State => s.mem.cells p) h.cpu))
  refine ⟨a, b, ev, lrun, rrun, close l lc q lrun la lp, close r rc p rrun rb rp, la, rb, ?_, ?_, cost⟩
  · intro addr own outside
    exact (lp addr own outside).trans (congrArg (fun s : State => s.mem.cells addr) l.cpu)
  · intro addr own outside
    exact (rp addr own outside).trans (congrArg (fun s : State => s.mem.cells addr) r.cpu)

end Crypto.Ed25519.Verify.ARM64
