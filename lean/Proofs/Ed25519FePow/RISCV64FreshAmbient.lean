import Proofs.Ed25519FePow.RISCV64FreshPlatform
import Proofs.BlsFpSqrt.RISCVStandardPowerView

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Reg Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText NativeOp BorrowedInstruction BorrowedSailTrace)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restrictMem restricted_scope restricted_read8 restricted_read32 restricted_read64
   restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)
open Crypto.BlsFpSqrt.RISCV64.Standard (widen_data)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)
open Crypto.X25519.Add.RISCV64 (memoryWords)

private theorem native_step_view (scope : BorrowScope) (op : NativeOp) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | orImmediate => rfl
  | core op =>
    cases op with
    | shiftRight => rfl
    | core op => exact Crypto.BlsFpSqrt.RISCV64.ViewOps.step_view scope op s

private theorem native_access_view (scope : BorrowScope) (op : NativeOp) (s : CPU) :
    op.accesses (view scope s) = op.accesses s :=
  op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩

private theorem native_frame (scope : BorrowScope) (s : CPU) (op : NativeOp)
    (rights : ∀ a ∈ op.accesses s, CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | orImmediate => rfl
  | core op =>
    cases op with
    | shiftRight => rfl
    | core op => exact Crypto.BlsFpSqrt.RISCV64.ViewOps.op_frame scope s op rights p outside

private theorem view_bits (scope : BorrowScope) (s : CPU) :
    instructionBits (view scope s).mem (view scope s).pc = instructionBits s.mem s.pc := by
  have low : (restrictMem scope s.mem).read16 s.pc = s.mem.read16 s.pc := by
    simp only [Arm64.Memory.read16, restricted_read8]
  simp only [instructionBits, view_pc, view_mem, low, restricted_read32]

set_option maxRecDepth 8192 in
theorem restore_trace {scope : BorrowScope} {s out : CPU} {events : List (List Access)}
    (path : BorrowedSailTrace scope.protected s events out) (actual : CPU) (start : s = view scope actual) :
    ∃ final, BorrowedSailTrace scope.protected actual events final ∧ out = view scope final ∧
      ∀ p, ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, start, fun _ _ => rfl⟩
  | @step s out op events proof rest ih =>
    subst s
    have access := native_access_view scope op actual
    have within : ∀ a ∈ op.accesses actual, a.Within scope.protected :=
      fun a h => proof.within a (access.symm ▸ h)
    have grants (a : Access) (h : a ∈ op.accesses actual) :=
      List.all_eq_true.mp proof.permitted.permitted a (access.symm ▸ h)
    have rights (a : Access) (h : a ∈ op.accesses actual) :=
      permitted_access_borrow (restricted_scope scope actual.mem) a (grants a h)
    have current : BorrowedInstruction scope.protected actual op := by
      have code : ∀ j < 4, scope.protected (actual.pc + BitVec.ofNat 64 j) := proof.code
      refine ⟨code, ⟨proof.fetch.1, proof.fetch.2.1, ?_⟩, ?_, ⟨?_, ?_⟩, within, proof.valid⟩
      · exact (restricted_exec code).symm.trans proof.fetch.2.2
      · simpa only [view_bits] using proof.decoded
      · exact List.all_eq_true.mpr (fun a h => widen_data scope actual.mem a (grants a h))
      · simpa only [access] using proof.permitted.placed
    obtain ⟨final, tail, equal, frame⟩ := ih (op.step actual) (native_step_view scope op actual)
    rw [access]
    exact ⟨final, .step current tail, equal, fun p hp => (frame p hp).trans (native_frame scope actual op rights p hp)⟩

/-- The caller supplies permissions only for the code, operands and documented writable regions. -/
structure Call (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  even : base.toNat % 2 = 0
  text : CallerText instructions base 196 cpu
  multiplier : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (base + 400#64) 670 cpu
  stack : ByteArea cpu (stackRegion cpu).base 272
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackFits : 272 ≤ (cpu.reg 2#5).toNat
  inputRAM : RAMWindow (inputRegion cpu).base 32
  exponentRAM : RAMWindow (exponentRegion cpu).base 32
  outputRAM : RAMWindow (outputRegion cpu).base 32
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  exponentFits : EthLib.Base.ByteOrder.ofLE (fieldAt cpu (cpu.reg 11#5)) < 2 ^ 255
  returnEven : (cpu.reg 1#5).toNat % 2 = 0
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackExponent : (stackRegion cpu).Disjoint (exponentRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackCode : (stackRegion cpu).Disjoint (entryRegion base)
  stackMultiplier : (stackRegion cpu).Disjoint (multiplierRegion base)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  outputExponent : (outputRegion cpu).Disjoint (exponentRegion cpu)
  outputCode : (outputRegion cpu).Disjoint (entryRegion base)
  outputMultiplier : (outputRegion cpu).Disjoint (multiplierRegion base)
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  exponentRead : ∀ p, (exponentRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true

theorem scope_view (base : Addr) (sc : BorrowScope) (s : CPU) : scope base (view sc s) = scope base s := rfl

theorem field_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    fieldAt (view sc s) p = fieldAt s p := by
  simp only [fieldAt, memoryWords, view_mem, restricted_read64]

private theorem clip_text {sc : BorrowScope} {s : CPU} {addr : Addr} {bytes : Nat} {image : List (Array UInt8)}
    (text : CallerText image addr bytes s) (held : ∀ i < bytes, sc.protected (addr + BitVec.ofNat 64 i)) :
    CallerText image addr bytes (view sc s) := by
  refine ⟨?_, text.ram, (restricted_exec held).trans text.exec, text.length⟩
  intro i hi
  simpa only [view_mem, restricted_read8] using text.loaded i hi

private theorem one_byte {P : Addr → Prop} {p : Addr} (held : P p) :
    ∀ i < 1, P (p + BitVec.ofNat 64 i) := by
  intro i hi
  have zero : i = 0 := by omega
  subst i
  show P (p + 0#64); simpa only [BitVec.add_zero] using held

noncomputable def Call.clipped {base : Addr} (c : Call base) : Invocation base := by
  let sc := scope base c.cpu
  refine {
    cpu := view sc c.cpu
    entry := c.entry
    even := c.even
    text := clip_text c.text (fun i hi => .inl (.inl (caller_region_contains_offset
      (entryRegion base) c.text.ram.noWrap i hi)))
    multiplier := clip_text c.multiplier (fun i hi => .inl (.inr (.inl (caller_region_contains_offset
      (multiplierRegion base) c.multiplier.ram.noWrap i hi))))
    stack := ?_
    stackAligned := c.stackAligned
    stackFits := c.stackFits
    inputRAM := c.inputRAM
    exponentRAM := c.exponentRAM
    outputRAM := c.outputRAM
    inputAligned := c.inputAligned
    exponentAligned := c.exponentAligned
    outputAligned := c.outputAligned
    exponentFits := ?_
    returnEven := c.returnEven
    stackInput := c.stackInput
    stackExponent := c.stackExponent
    stackOutput := c.stackOutput
    stackCode := c.stackCode
    stackMultiplier := c.stackMultiplier
    outputInput := c.outputInput
    outputExponent := c.outputExponent
    outputCode := c.outputCode
    outputMultiplier := c.outputMultiplier
    inputRead := ?_
    exponentRead := ?_
    outputWrite := ?_
    permissions := restricted_scope sc c.cpu.mem }
  · refine ⟨c.stack.ram, c.stack.aligned, ?_, ?_⟩
    · intro i hi
      exact (restricted_read (one_byte (P := sc.protected) (.inr (.inl (caller_region_contains_offset
        (stackRegion c.cpu) c.stack.ram.noWrap i hi))))).trans (c.stack.read i hi)
    · intro i hi
      exact (restricted_write (one_byte (P := sc.exclusive) (.inl (caller_region_contains_offset
        (stackRegion c.cpu) c.stack.ram.noWrap i hi)))).trans (c.stack.write i hi)
  · simpa only [field_view, view_register] using c.exponentFits
  · intro p h
    exact (restricted_read (one_byte (P := sc.protected) (.inl (.inr (.inr (.inl h)))))).trans (c.inputRead p h)
  · intro p h
    exact (restricted_read (one_byte (P := sc.protected) (.inl (.inr (.inr (.inr h)))))).trans (c.exponentRead p h)
  · intro p h
    exact (restricted_write (one_byte (P := sc.exclusive) (.inr h))).trans (c.outputWrite p h)

end Crypto.Ed25519.FePow.RISCV64
