import Proofs.Ed25519PointDecode.X86Finished

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event savedReg platformState)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)
open Crypto.Ed25519.PointEncode.ARM64 (slice_inside)
open Crypto.X25519.Add (Words)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding)

abbrev LiteralContract {base : Val} (c : Caller base) :=
  ∀ off, (Slot.literal off).Valid → slotValue c c.cpu (.literal off) = literalValue off

attribute [local irreducible] signCalls freeze mul checkRoot candidateCalls RISCV64.selectedRoot canonicalInteger in
set_option maxHeartbeats 1800000 in
theorem decoderResult_reference (s : Cpu) :
    (decoderResult s).map (fun x => (x, originalOrdinate s, PointDecode.one, mul x (originalOrdinate s))) =
    decodeCalls (inputBytes s) := by
  have y : PointDecode.y (inputBytes s) = canonicalInteger s % 2^255 := by
    unfold PointDecode.y
    rw [inputBytes_integer]
  have sign : PointDecode.sign (inputBytes s) = originalSign s := by
    unfold PointDecode.sign originalSign
    rw [inputBytes_integer]
  unfold decoderResult decodeCalls
  simp only [y, sign]
  split
  · rfl
  · have ref := RISCV64.selectedRoot_reference (originalOrdinate s)
    change _ = (checkRoot (candidateCalls (originalOrdinate s))).bind _
    cases root : RISCV64.selectedRoot (originalOrdinate s) with
    | none => rw [root] at ref; rw [← ref]; rfl
    | some pair =>
      obtain ⟨corrected, raw⟩ := pair
      rw [root] at ref
      rw [← ref]
      change (signCalls (originalSign s) (freeze raw)).map (fun x =>
        (x, originalOrdinate s, PointDecode.one, mul x (originalOrdinate s))) =
        (signCalls (originalSign s) (freeze raw)).bind (fun x =>
          some (x, originalOrdinate s, PointDecode.one, mul x (originalOrdinate s)))
      cases signCalls (originalSign s) (freeze raw) <;> rfl

structure ScheduledDecode {base : Val} (c : Caller base) (env : Environment (Borrowed base c.cpu))
    (tick : Nat) (events : List Event) (out : Cpu) : Prop where
  path : ScheduledPath base c.auth env tick c.cpu events out
  bound : events.length ≤ instructionBound
  owned : ∀ e ∈ events, CallAccess (Borrowed base c.cpu) (Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2)
  live : out.ms = none
  pc : out.rip = SavedLink c.cpu
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  status : out.regs.get .rax = expectedStatus (decoderResult c.cpu)
  reference : (decoderResult c.cpu).map (fun x =>
    (x, originalOrdinate c.cpu, PointDecode.one, mul x (originalOrdinate c.cpu))) = decodeCalls (inputBytes c.cpu)
  frame : ∀ p, (Borrowed base c.cpu).protected p → ¬(storage c.cpu).Contains p →
    ((decoderResult c.cpu).isNone ∨ ¬(callerOutput c.cpu).Contains p) → out.mem.read p = c.cpu.mem.read p
  output : ∀ x, decoderResult c.cpu = some x →
    fieldAt out (c.cpu.regs.get .rsi) = x ∧
    fieldAt out (c.cpu.regs.get .rsi + 32#64) = originalOrdinate c.cpu ∧
    fieldAt out (c.cpu.regs.get .rsi + 64#64) = PointDecode.one ∧
    fieldAt out (c.cpu.regs.get .rsi + 96#64) = mul x (originalOrdinate c.cpu)

private theorem Caller.codeHeld {base : Val} (c : Caller base) (r : Routine) (j : Nat)
    (fit : j < byteLength r.image) : (Borrowed base c.cpu).protected (r.address base + BitVec.ofNat 64 j) :=
  .inl (.inl (r.inside c.linkedValid _ (caller_region_contains_offset _ (r.valid c.linkedValid) j fit)))

private theorem Caller.decoderHeld {base : Val} (c : Caller base) (j : Nat)
    (fit : j < byteLength instructions) : (Borrowed base c.cpu).protected (base + BitVec.ofNat 64 j) := by
  simpa only [Routine.address, Routine.offset, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using c.codeHeld .decode j fit

attribute [local irreducible] Mem.readSize fieldAt decoderResult in
set_option maxHeartbeats 1800000 in
private theorem Caller.schedules {base : Val} (c : Caller base) {out : Cpu} {events : List Event}
    (cold : Finished c c.cpu out events (decoderResult c.cpu))
    (bound : events.length ≤ instructionBound) (env : Environment (Borrowed base c.cpu)) (tick : Nat) :
    ∃ result, ScheduledDecode c env tick events result := by
  obtain ⟨m, path, kept⟩ := cold.path.scheduled c.permissions
    c.decoderHeld (c.codeHeld .pow) (c.codeHeld .mul) (c.codeHeld .add) (c.codeHeld .sub) (c.codeHeld .freeze)
    env tick c.cpu.mem (KeepsBorrowed.refl _ _)
  let actual := {out with mem := m}
  have field (off : Nat) (fits : off + 32 ≤ 128) :
      fieldAt actual (outputRange c off).base = fieldAt out (outputRange c off).base := by
    unfold fieldAt
    apply congrArg Words.bytes
    apply memoryWordsAgrees _ _ _
      (show (Crypto.X25519.Add.fieldRegion (outputRange c off).base).Valid from outputRange_valid c off fits)
    intro p hit
    exact kept p (.inr (.inr (outputRange_inside c fits p hit)))
  refine ⟨actual, ⟨path.widen (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1),
    bound, cold.path.accesses c.permissions, cold.live, cold.pc, cold.stack, cold.saved, cold.path.platform, cold.status, decoderResult_reference _,
    fun p held away keep => (kept p held).trans (cold.frame p away keep), ?_⟩⟩
  intro x some
  obtain ⟨x', y', z', t'⟩ := cold.output x some
  have fx := field 0 (by decide)
  have fy := field 32 (by decide)
  have fz := field 64 (by decide)
  have ft := field 96 (by decide)
  simp only [outputRange_base, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at fx fy fz ft
  exact ⟨fx.trans x', fy.trans y', fz.trans z', ft.trans t'⟩

theorem Caller.decodeFromOriginal {base : Val} (c : Caller base) (literal : LiteralContract c)
    (env : Environment (Borrowed base c.cpu)) (tick : Nat) :
    ∃ out events, ScheduledDecode c env tick events out := by
  obtain ⟨terminal, events, native, bound, _⟩ := c.nativeDecode literal
  obtain ⟨out, scheduled⟩ := c.schedules native bound env tick
  exact ⟨out, events, scheduled⟩

theorem Caller.pairedSchedules {base : Val} (c : Caller base) (literal : LiteralContract c)
    (a b : Environment (Borrowed base c.cpu)) (first second : Nat) :
    ∃ out other events, ScheduledDecode c a first events out ∧ ScheduledDecode c b second events other := by
  obtain ⟨terminal, events, native, bound, _⟩ := c.nativeDecode literal
  obtain ⟨out, left⟩ := c.schedules native bound a first
  obtain ⟨other, right⟩ := c.schedules native bound b second
  exact ⟨out, other, events, left, right⟩

theorem Caller.pairedPublic {base : Val} (c d : Caller base) (same : SamePublic c d)
    (leftLiteral : LiteralContract c) (rightLiteral : LiteralContract d)
    (a : Environment (Borrowed base c.cpu)) (b : Environment (Borrowed base d.cpu))
    (first second : Nat) :
    ∃ out other events, ScheduledDecode c a first events out ∧ ScheduledDecode d b second events other := by
  obtain ⟨leftEnd, leftEvents, leftRun, leftBound, leftTrace⟩ := c.nativeDecode leftLiteral
  obtain ⟨rightEnd, rightEvents, rightRun, rightBound, rightTrace⟩ := d.nativeDecode rightLiteral
  have matchTrace := leftTrace.paired rightTrace same
  obtain ⟨out, left⟩ := c.schedules leftRun leftBound a first
  obtain ⟨other, right⟩ := d.schedules rightRun rightBound b second
  exact ⟨out, other, leftEvents, left, matchTrace.symm ▸ right⟩

theorem Caller.pairedBorrowed {base : Val} (c : Caller base) (literal : LiteralContract c)
    (m : Mem) (same : KeepsBorrowed (Borrowed base c.cpu) c.cpu.mem.read m.read)
    (a b : Environment (Borrowed base c.cpu)) (first second : Nat) :
    ∃ out other events, ScheduledDecode c a first events out ∧
      ScheduledPath base c.auth b second {c.cpu with mem := m} events other := by
  obtain ⟨terminal, events, native, bound, _⟩ := c.nativeDecode literal
  obtain ⟨out, left⟩ := c.schedules native bound a first
  obtain ⟨result, right, _⟩ := native.path.scheduled c.permissions
    c.decoderHeld (c.codeHeld .pow) (c.codeHeld .mul) (c.codeHeld .add) (c.codeHeld .sub)
    (c.codeHeld .freeze) b second m same
  exact ⟨out, {terminal with mem := result}, events, left,
    right.widen (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)⟩

end Crypto.Ed25519.PointDecode.X86_64
