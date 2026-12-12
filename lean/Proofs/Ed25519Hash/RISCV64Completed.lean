import Proofs.Ed25519Hash.RISCV64FinalAdmission
import Proofs.Ed25519Hash.RISCV64Return

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem restricted_scope restricted_read64 restricted_read8)
open Crypto.SHA512Final.RISCV64
open Crypto.SHA512Update.ARM64 (readInput read_chain_word)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode forwardEven)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Reference.SHA512Final (Input digestState finalize)
open Crypto.Reference.Ed25519HashRFC (reference)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlices_disjoint)

theorem FinalReady.chain {base : Addr} {c : ClosingCall base} {s : CPU} {streamTrace} (r : FinalReady c s streamTrace) :
    ChainLoaded (finalView base (finalArg s)) c.fullInput := by
  intro i
  change (restrictMem _ (finalArg s).mem).read64 _ = _
  rw [restricted_read64]
  change (finalArg s).mem.read64 ((finalArg s).reg 10#5 + BitVec.ofNat 64 (8 * i.val)) = _
  rw [← read_chain_word, r.input]

theorem FinalReady.tail {base : Addr} {c : ClosingCall base} {s : CPU} {streamTrace} (r : FinalReady c s streamTrace) :
    TailLoaded (finalView base (finalArg s)) c.fullInput := by
  rw [← r.input]
  intro j
  change (restrictMem _ (finalArg s).mem).read8 _ = _
  rw [restricted_read8]
  change (finalArg s).mem.read8 ((finalArg s).reg 10#5 + 72#64 + BitVec.ofNat 64 j.val) =
    ((Vector.ofFn (fun i : Fin _ =>
      UInt8.ofBitVec ((finalArg s).mem.read8 ((finalArg s).reg 10#5 + 72#64 + BitVec.ofNat 64 i.val))))[j.val]).toBitVec
  rw [Vector.getElem_ofFn]

theorem FinalReady.even {base : Addr} {c : ClosingCall base} {s : CPU} {streamTrace} (r : FinalReady c s streamTrace) :
    ((finalView base (finalArg s)).reg 1#5).toNat % 2 = 0 :=
  r.link.symm ▸ forwardEven base 94 c.text.even (by decide)

theorem FinalReady.rights {base : Addr} {c : ClosingCall base} {s : CPU} {streamTrace} (_ : FinalReady c s streamTrace) :
    ScopedPermissions (scope (finalBase base) (finalView base (finalArg s))) (finalView base (finalArg s)).mem :=
  restricted_scope _ _

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency true in
theorem ClosingCall.digestReference {base : Addr} (c : ClosingCall base) :
    (digestState c.fullInput).bytes = (reference c.prefixBytes c.message.bytes).2 := by
  have eq : (0, (finalize c.toStreamingCall.fullInput).2.2) =
      reference c.prefixBytes c.message.bytes := by
    exact Crypto.Ed25519.Hash.byteList_agrees c.prefixBytes c.message c.toStreamingCall.prefixLength c.totalFits
  have digest := congrArg (fun x : Nat × Vector UInt8 64 => x.2) eq
  change (digestState c.toStreamingCall.fullInput).bytes = _ at digest
  exact digest

structure Finalized {base : Addr} (c : ClosingCall base) (out : CPU) (events : List (List Access)) : Prop where
  path : BorrowedSailTrace c.scope.protected c.cpu events out
  pc : out.pc = base + 94#64
  sp : out.reg 2#5 = frameBase c.cpu
  status : out.reg 10#5 = 0#64
  outer : OuterSaved c.cpu out
  bytes : ∀ i : Fin 64, out.mem.read8 (c.cpu.reg 13#5 + BitVec.ofNat 64 i.val) =
    (reference c.prefixBytes c.message.bytes).2[i.val].toBitVec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem FinalReady.compose {base : Addr} {c : ClosingCall base} {s : CPU} {streamTrace} (f : FinalReady c s streamTrace)
    {entryOut : CPU} {events}
    (path : BorrowedSailTrace (scope (finalBase base) (finalView base (finalArg s))).protected
      (finalView base (finalArg s)) events entryOut)
    (value : SerialResult (finalView base (finalArg s)) entryOut c.fullInput) :
    ∃ out, Finalized c out (f.events ++ events) ∧ out.regs = entryOut.regs := by
  have path' : BorrowedSailTrace (scope (finalBase base) (finalArg s)).protected (finalView base (finalArg s)) events entryOut := path
  obtain ⟨out, child, state, frame⟩ := path'.liftView f.subset
  rw [state] at value
  have abi := value.abi
  have returnPC : out.pc = (finalArg s).reg 1#5 := abi.returns
  have stack : out.reg 2#5 = (finalArg s).reg 2#5 := abi.stack
  have status : out.reg 10#5 = 0#64 := abi.status
  refine ⟨out, ⟨f.path.append child, returnPC.trans f.link, stack.trans f.sp, status, ?_, ?_⟩, ?_⟩
  · have valid : (fullFrame c.cpu).Valid := c.updateLink.frameRAM.noWrap
    have geo := f.geo
    intro p saved
    refine (frame p ?_).trans (f.saved p saved)
    rintro (ctx | dest | child)
    · change (context (finalView base (finalArg s))).Contains p at ctx
      rw [geo.context] at ctx
      exact regionSlices_disjoint _ 864 200 1168 104 valid (by decide)
        (by change 1168 + 104 ≤ 1280; decide) p ⟨ctx, saved⟩
    · change (digest (finalView base (finalArg s))).Contains p at dest
      rw [geo.out] at dest
      exact c.outputFrame p ⟨dest, outerSaves_inside _ valid _ saved⟩
    · change (stackRegion (finalView base (finalArg s))).Contains p at child
      rw [geo.stack] at child
      exact regionSlices_disjoint _ 0 864 1168 104 valid (by decide)
        (by change 1168 + 104 ≤ 1280; decide) p ⟨child, saved⟩
  · intro i
    have bytes := value.digest i
    change (restrictMem _ out.mem).read8 ((finalArg s).reg 11#5 + BitVec.ofNat 64 i.val) =
      (digestState c.fullInput).bytes[i.val].toBitVec at bytes
    rw [restricted_read8, f.output, c.digestReference] at bytes
    exact bytes
  · exact (congrArg CPU.regs state).symm

structure Finished {base : Addr} (c : ClosingCall base) (out : CPU) (events : List (List Access)) : Prop where
  path : BorrowedSailTrace c.scope.protected c.cpu events out
  abi : ReturnedABI c.cpu out
  bytes : ∀ i : Fin 64, out.mem.read8 (c.cpu.reg 13#5 + BitVec.ofNat 64 i.val) =
    (reference c.prefixBytes c.message.bytes).2[i.val].toBitVec

theorem Finalized.close {base : Addr} {c : ClosingCall base} {out : CPU} {events}
    (r : Finalized c out events) (rights : ScopedPermissions c.scope c.cpu.mem) :
    Finished c (returned out) (events ++ observePolyCode (callerLeave 304) out) := by
  obtain ⟨last, abi, memory⟩ := return_replay c.text r.path rights r.pc r.sp r.status
    c.updateLink.frameRAM c.updateLink.stackAligned c.updateLink.frameRead r.outer c.returnEven
  exact ⟨r.path.append last, abi, fun i => by rw [memory]; exact r.bytes i⟩

theorem finished {base : Addr} (c : ClosingCall base) (rights : ScopedPermissions c.scope c.cpu.mem) :
    ∃ out events, Finished c out events := by
  obtain ⟨_, _, stream⟩ := throughUpdates c.toStreamingCall rights
  obtain ⟨r⟩ := finalReady c stream rights
  obtain ⟨events, child, value⟩ := final_serial_outcome r.admit r.rights r.chain r.tail r.even
  obtain ⟨out, closed, _⟩ := r.compose child value
  exact ⟨_, _, closed.close rights⟩

end Crypto.Ed25519.Hash.RISCV64
