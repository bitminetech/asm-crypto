import Proofs.Ed25519Verify.ARM64Equal

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Reference.Ed25519VerifyRFC (Result)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PublicKey.ARM64 (linkedInstruction)
open Crypto.Ed25519.PointEncode.ARM64 (WritesInside operation_frame)
open Crypto.SHA512Final.ARM64 (MachineState)
open private stepFrame from Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrameCore

def serialScope (root : State) (ambient : BorrowScope) : BorrowScope :=
  ⟨ambient.protected, fun p => (localFrame root.sp).Contains p ∨ (flagArea root).Contains p⟩

private theorem readScope {scope : BorrowScope} {root : State} {r : Region} (src : RootRead scope root r) :
    RootRead (serialScope root scope) root r :=
  ⟨src.valid, fun p h => .inl (src.owns p h), src.outside, src.readable⟩

def EntryInput.serialInput {profile base scope root text} (a : EntryInput profile base scope root text) :
    EntryInput profile base (serialScope root scope) root text := by
  have p := a.prelude
  have c := a.products
  have r := c.reduce
  refine {
    prelude := ⟨p.pc, p.live, p.code, p.verifyTextValid, p.verifyTextContains, fun p h => .inl h, p.stack,
      fun x h => .inl (p.textOwned x h), p.textApart, p.decoder, p.baseAlign, p.keyValid, p.keyApart,
      fun x h => .inl (p.keyOwned x h), p.keyRead⟩
    products := ⟨⟨readScope c.scalars.signature, readScope c.scalars.order, c.scalars.literal⟩, c.hash,
      ⟨r.code, r.codeFit, r.codeInside, r.pool, r.poolInside, r.poolWords⟩, c.multiply,
      ⟨readScope c.basePoint.read, c.basePoint.bytes⟩⟩
    negation := a.negation, addition := a.addition, encoding := a.encoding,
    flag := ⟨a.flag.valid, fun p h => .inr h, a.flag.outside, a.flag.writable⟩, flagText := a.flagText,
    message := a.message, extent := a.extent, messageRead := readScope a.messageRead,
    messageAligned := a.messageAligned, messageLayout := a.messageLayout,
    messageFits := a.messageFits, messageEncoded := a.messageEncoded }

theorem Schedule.serialFrame {scope : BorrowScope} {tick : Nat} {s out : MachineState} {ev}
    (run : Schedule (stationary scope) tick s ev out) (p : BitVec 64) (outside : ¬scope.exclusive p) :
    out.cpu.mem.cells p = s.cpu.mem.cells p := by
  induction run with
  | done => rfl
  | @step _ before _ _ instr _ allowed _ _ _ access _ _ ih =>
    have write : WritesInside scope instr before.cpu := by
      intro a member writing i fits
      exact access.2.1 _ ⟨a, member, writing, i, fits, rfl⟩
    have kept : (execute instr before.cpu).mem.cells p = before.cpu.mem.cells p := by
      rcases allowed with localOp | linked
      · cases localOp with
        | pure e => rw [e.keepsMemory]
        | call => rfl
        | localStep e => exact operation_frame scope _ _ (.localStep e) write p outside
      · apply stepFrame instr before.cpu p linked
        intro a ha hw i hi eq
        exact outside (eq ▸ write a ha hw i hi)
    exact ih.trans kept

structure SerialOutcome (root out : State) (spec : Result) : Prop where
  returns : Returned root out spec.status.toBitVec
  flag : out.mem.read64 (root.readReg64 .x3) = match spec.valid with
    | none => root.mem.read64 (root.readReg64 .x3)
    | some v => if v then 1#64 else 0#64
  frame : ∀ p, ¬(localFrame root.sp).Contains p →
    (spec.valid = none ∨ ¬(flagArea root).Contains p) → out.mem.cells p = root.mem.cells p

attribute [local irreducible] EntryInput.spec instructionBound

set_option maxHeartbeats 1500000 in
theorem equal_serial {profile base scope root text}
    (c : EntryInput profile base scope root text) (fpcr : BitVec 32) :
    ∃ out ev, Schedule (stationary (serialScope root scope)) 0 ⟨root, fpcr⟩ ev ⟨out, fpcr⟩ ∧
      SerialOutcome root out c.spec ∧ ev.length ≤ instructionBound base root.sp c.message.bytes.size := by
  let narrowed : EntryInput profile base (serialScope root scope) root text := c.serialInput
  have spec_eq : narrowed.spec = c.spec := by
    unfold EntryInput.spec
    rfl
  have agree : SamePublic narrowed narrowed := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨out, _, ev, run, _, value, _, bound⟩ :=
    equal narrowed narrowed agree (stationary _) (stationary _) 0 0 fpcr fpcr
  rw [spec_eq] at value
  refine ⟨out, ev, run, ⟨value.returns, value.flag, ?_⟩, bound⟩
  intro addr stackOutside flag
  by_cases hit : (flagArea root).Contains addr
  · exact value.frame addr (.inr (.inr hit)) stackOutside flag
  · exact Schedule.serialFrame run addr (fun h => h.elim stackOutside hit)

#print axioms equal_serial

end Crypto.Ed25519.Verify.ARM64
