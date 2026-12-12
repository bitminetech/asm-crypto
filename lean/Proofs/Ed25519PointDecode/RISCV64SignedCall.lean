import Proofs.Ed25519PointDecode.RISCV64RejectedCall

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Poly1305.RISCV64 (execute dataEvents)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_inside disjointSlices)
open Crypto.Ed25519.PointEncode.RISCV64 (heldField)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open EthLib.Base.ByteOrder (toLE ofLE)
open PointEncode (Encoding)

theorem localFieldStorage {base : Addr} {scope : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base scope s) (sp : state.reg 2#5 = (frameArea s).base)
    {off : Nat} (fit : off + 32 ≤ 352) (p : Addr) :
    (localField state off).Contains p → (storageArea s).Contains p := by
  have frame : (⟨state.reg 2#5, 352⟩ : Region).Valid := by
    rw [workingFrame sp]
    exact Crypto.Ed25519.PointEncode.ARM64.slice_valid c.stack.ram.noWrap
      (by change 272 + 352 ≤ 736; decide) (by decide)
  intro member
  have inside := localField_inside state frame off fit p member
  rw [workingFrame sp] at inside
  exact slice_inside c.stack.ram.noWrap (by change 272 + 352 ≤ 736; decide) (by decide) p inside

theorem DecoderGeometry.keptLocal {base : Addr} {scope : BorrowScope} {s before after : CPU}
    (c : DecoderGeometry base scope s) (ctx : PrefixContext base scope before)
    (sp : before.reg 2#5 = (frameArea s).base) (sameSP : after.reg 2#5 = before.reg 2#5)
    (keeps : ∀ p, ¬(localField before 96).Contains p → ¬(localField before 160).Contains p →
      ¬(powerScratch before).Contains p → after.mem.cells p = before.mem.cells p)
    {off : Nat} (fit : off + 32 ≤ 352) (aligned : off % 32 = 0) (first : off ≠ 96) (second : off ≠ 160) :
    fieldAt after (localField after off).base = fieldAt before (localField before off).base := by
  have same : localField after off = localField before off := by simp only [localField, sameSP]
  rw [same]
  apply heldField (localField_valid before ctx.placement.stack off fit) rfl
  intro p member
  apply keeps p
  · exact fun hit => localField_disjoint before ctx.placement.stack off 96 fit (by decide)
      aligned (by decide) first p ⟨member, hit⟩
  · exact fun hit => localField_disjoint before ctx.placement.stack off 160 fit (by decide)
      aligned (by decide) second p ⟨member, hit⟩
  · intro hit
    have area := localField_inside before ctx.placement.stack off fit p member
    rw [workingFrame sp] at area
    rw [powerStorage sp] at hit
    exact disjointSlices (lo := 0) (hi := 272) (lowCount := 272) (highCount := 352)
      c.stack.ram.noWrap (by change 0 + 272 ≤ 736; decide) (by change 272 + 352 ≤ 736; decide)
      (by decide) (by decide) (by decide) p ⟨hit, area⟩

theorem DecoderGeometry.keptOutside {base : Addr} {scope : BorrowScope} {s before after : CPU}
    (c : DecoderGeometry base scope s) (sp : before.reg 2#5 = (frameArea s).base)
    (keeps : ∀ p, ¬(localField before 96).Contains p → ¬(localField before 160).Contains p →
      ¬(powerScratch before).Contains p → after.mem.cells p = before.mem.cells p)
    (p : Addr) (outside : ¬(storageArea s).Contains p) :
    after.mem.cells p = before.mem.cells p := by
  apply keeps p (fun h => outside (localFieldStorage c sp (by decide) p h))
    (fun h => outside (localFieldStorage c sp (by decide) p h))
  rw [powerStorage sp]
  exact fun h => outside (slice_inside c.stack.ram.noWrap
    (by change 0 + 272 ≤ 736; decide) (by decide) p h)

theorem DecoderGeometry.keptSaved {base : Addr} {scope : BorrowScope} {s before after : CPU}
    (c : DecoderGeometry base scope s) (ctx : PrefixContext base scope before)
    (sp : before.reg 2#5 = (frameArea s).base)
    (keeps : ∀ p, ¬(localField before 96).Contains p → ¬(localField before 160).Contains p →
      ¬(powerScratch before).Contains p → after.mem.cells p = before.mem.cells p)
    (p : Addr) (member : (saveArea s).Contains p) :
    after.mem.cells p = before.mem.cells p := by
  have outside (off : Nat) (fit : off + 32 ≤ 352) : ¬(localField before off).Contains p := by
    intro hit
    exact c.savedOutsideLocals member (sp ▸ localField_inside before ctx.placement.stack off fit p hit)
  exact keeps p (outside 96 (by decide)) (outside 160 (by decide)) (c.savedOutsideNested sp member)

structure SignedCall (base : Addr) (scope : BorrowScope) (s state : CPU)
    (x : Option Encoding) (events : List (List Access)) (parts : List Part) : Prop where
  path : BorrowedSailTrace scope.protected s events state
  observed : ∃ early tail, events = early ++ tail ∧ CandidateTrace base s early ∧
    PublicTrace base s parts tail
  count : events.length ≤ 22 * fieldStageBound + 225
  context : PrefixContext base scope state
  pc : state.pc = base + (if x.isSome then 474#64 else 556#64)
  sp : state.reg 2#5 = (frameArea s).base
  pointer : state.reg 8#5 = s.reg 11#5
  x : ∀ value, x = some value → fieldAt state (localField state 96).base = value
  y : fieldAt state (localField state 0).base = toLE 32 (canonicalInteger s % 2^255)
  one : fieldAt state (localField state 320).base = PointDecode.one
  outside : ∀ p, ¬(storageArea s).Contains p → state.mem.cells p = s.mem.cells p
  saves : ∀ p, (saveArea s).Contains p → state.mem.cells p = (savedFrame s).mem.cells p

set_option maxHeartbeats 2000000 in
theorem DecoderGeometry.signed {base : Addr} {scope : BorrowScope} {s : CPU} {raw : Encoding} {corrected : Bool}
    (c : DecoderGeometry base scope s) (pc : s.pc = base)
    (canonical : canonicalInteger s % 2^255 < PointEncode.prime)
    (root : selectedRoot (toLE 32 (canonicalInteger s % 2^255)) = some (corrected, raw)) :
    ∃ state events, SignedCall base scope s state (signCalls (canonicalInteger s / 2^255) (freeze raw)) events
      (rootFinishParts (toLE 32 (canonicalInteger s % 2^255)) corrected ++
        signParts (canonicalInteger s / 2^255) (freeze raw)) := by
  obtain ⟨start, events, reaches, count, ctx, site, sp, pointer, sign, candidate, keeps, saved, setupTrace⟩ := c.candidate pc canonical
  let selected := execute (selectRoot 32) start
  let first := execute firstCheck selected
  have selSP : selected.reg 2#5 = (frameArea s).base := (selectRoot_effect start 32#64).2.2.1.trans sp
  have firstSP : first.reg 2#5 = (frameArea s).base := (firstCheck_effect selected).2.2.trans selSP
  have selRead p h := executeKeepsRead (selectRoot 32) start p 1 (reaches.keepsRead p 1 h)
  have firstRead p h := executeKeepsRead firstCheck selected p 1 (selRead p h)
  have lit (off : Nat) (fit : SourceSlot (.literal off)) :
      fieldAt start (base + BitVec.ofNat 64 off) = literalValue fieldOperations off := by
    change fieldAt start (literalArea base off).base = _
    rw [← c.exactLiterals off fit]
    exact heldField (c.literals off fit).noWrap rfl
      (fun p h => keeps p (fun hit => c.stackLiteral off fit p ⟨hit, h⟩))
  obtain ⟨fixed, middle, frozen⟩ := freezeRootAfterChecks ctx site candidate root lit
    (c.firstData selRead selSP) (c.secondData firstRead firstSP) sp
  have fixedSP := frozen.stack.trans sp
  have fixedSign := (congrArg BitVec.toNat frozen.sign).trans sign
  have bit : canonicalInteger s / 2^255 ≤ 1 := by
    have bound := EthLib.Base.ByteOrder.ofLE_lt (fieldAt s (s.reg 10#5))
    rw [referenceEncoding] at bound
    change canonicalInteger s < 256^32 at bound
    omega
  have fixedPath := reaches.append frozen.path
  have zero := (c.keptLocal ctx sp frozen.stack frozen.memory (off := 288)
    (by decide) (by decide) (by decide) (by decide)).trans candidate.zero
  obtain ⟨state, tail, signed⟩ := signRootSail frozen.context frozen.pc frozen.root fixedSign bit zero
    (c.nonzeroData (fun p h => fixedPath.keepsRead p 1 h) fixedSP)
    (fun _ mem stack => c.parityData (fun p h => mem.symm ▸ fixedPath.keepsRead p 1 h) (stack.trans fixedSP)) fixedSP
  refine ⟨state, _, fixedPath.append signed.sail, ?_, ?_, signed.context, signed.pc, signed.stack.trans fixedSP,
    signed.output.trans (frozen.output.trans pointer), signed.value, ?_, ?_, ?_, ?_⟩
  · exact ⟨events, middle ++ tail, List.append_assoc .., setupTrace, frozen.observed.append signed.observed⟩
  · simp only [List.length_append]
    have a := frozen.count
    have b := signed.count
    omega
  · exact (c.keptLocal frozen.context fixedSP signed.stack signed.keeps (off := 0)
      (by decide) (by decide) (by decide) (by decide)).trans
      ((c.keptLocal ctx sp frozen.stack frozen.memory (off := 0)
      (by decide) (by decide) (by decide) (by decide)).trans candidate.y)
  · exact (c.keptLocal frozen.context fixedSP signed.stack signed.keeps (off := 320)
      (by decide) (by decide) (by decide) (by decide)).trans
      ((c.keptLocal ctx sp frozen.stack frozen.memory (off := 320)
      (by decide) (by decide) (by decide) (by decide)).trans candidate.one)
  · intro p outside
    exact (c.keptOutside fixedSP signed.keeps p outside).trans
      ((c.keptOutside sp frozen.memory p outside).trans (keeps p outside))
  · intro p inside
    exact (c.keptSaved frozen.context fixedSP signed.keeps p inside).trans
      ((c.keptSaved ctx sp frozen.memory p inside).trans (saved p inside))

end Crypto.Ed25519.PointDecode.RISCV64
