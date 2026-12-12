import Proofs.Ed25519PointEncode.RISCV64RootSerial

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction)

open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea field_view restore_trace)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restricted_scope restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)

/-- Only the borrowed regions require grants in the original machine. -/
structure Call (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  even : base.toNat % 2 = 0
  text : CallerText encodeInstructions base 158 cpu
  power : CallerText Crypto.Ed25519.FePow.RISCV64.instructions (powerBase base) 196 cpu
  multiply : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (multiplyBase base) 670 cpu
  freeze : CallerText Crypto.Ed25519.Freeze.riscvInstructions (freezeBase base) 186 cpu
  stack : ByteArea cpu (stackRegion cpu).base 480
  stackFits : 480 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  inputRAM : RAMWindow (inputRegion cpu).base 128
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  outputRAM : RAMWindow (outputRegion cpu).base 32
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  exponentRAM : RAMWindow (exponentRegion base).base 32
  exponentAligned : (exponentRegion base).base.toNat % 8 = 0
  exponentRead : ∀ p, (exponentRegion base).Contains p → cpu.mem.canRead p 1 = true
  returnEven : (cpu.reg 1#5).toNat % 2 = 0
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬readFootprint base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬readFootprint base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  inputValid : WellFormed (pointAt cpu)
  literal : (memoryWords cpu (exponentRegion base).base).bytes = inverseExponent
  addressAlignment : base.toNat % 8 = 0

private theorem pointAt_view (sc : BorrowScope) (s : CPU) : pointAt (view sc s) = pointAt s := by
  unfold pointAt
  congr 1
  funext i
  simp only [inputRegion, view_register, view_mem, restricted_read8]

private theorem clip_text {sc : BorrowScope} {s : CPU} {addr : Addr} {bytes : Nat}
    {image : List (Array UInt8)} (text : CallerText image addr bytes s)
    (held : ∀ i < bytes, sc.protected (addr + BitVec.ofNat 64 i)) :
    CallerText image addr bytes (view sc s) := by
  refine ⟨?_, text.ram, (restricted_exec held).trans text.exec, text.length⟩
  intro i hi
  simpa only [view_mem, restricted_read8] using text.loaded i hi

private theorem oneByte {P : Addr → Prop} {p : Addr} (held : P p) :
    ∀ i < 1, P (p + BitVec.ofNat 64 i) := by
  intro i hi
  have zero : i = 0 := by omega
  subst i
  simpa only [BitVec.add_zero] using held

private theorem multiplierArea (base : Addr) :
    Crypto.Ed25519.FePow.RISCV64.multiplierRegion (powerBase base) = ⟨multiplyBase base, 670⟩ := by
  have address : powerBase base + 400#64 = multiplyBase base := by
    simp only [powerBase, multiplyBase, BitVec.add_assoc]
    rfl
  exact congrArg (fun p => (⟨p, 670⟩ : Region)) address

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
noncomputable def Call.toInvocation {base : Addr} (c : Call base) : Invocation base where
  cpu := view (borrow base c.cpu) c.cpu
  entry := c.entry
  even := c.even
  stackFits := c.stackFits
  stackAligned := c.stackAligned
  inputRAM := c.inputRAM
  inputAligned := c.inputAligned
  outputRAM := c.outputRAM
  outputAligned := c.outputAligned
  exponentRAM := c.exponentRAM
  exponentAligned := c.exponentAligned
  returnEven := c.returnEven
  stackShared := c.stackShared
  outputShared := c.outputShared
  stackOutput := c.stackOutput
  text := clip_text c.text (fun i hi => .inl (.inl
    (caller_region_contains_offset (encoderRegion base) c.text.ram.noWrap i hi)))
  power := clip_text c.power (fun i hi => .inl (.inr (.inl
    (caller_region_contains_offset (Crypto.Ed25519.FePow.RISCV64.entryRegion (powerBase base))
      c.power.ram.noWrap i hi))))
  multiply := clip_text c.multiply (fun i hi => by
    refine .inl (.inr (.inr (.inl ?_)))
    rw [multiplierArea]
    exact caller_region_contains_offset (⟨multiplyBase base, 670⟩ : Region) c.multiply.ram.noWrap i hi)
  freeze := clip_text c.freeze (fun i hi => .inl (.inr (.inr (.inr (.inl
    (caller_region_contains_offset (freezeRegion base) c.freeze.ram.noWrap i hi))))))
  stack := by
    refine ⟨c.stack.ram, c.stack.aligned, ?_, ?_⟩
    · intro i hi
      exact (restricted_read (oneByte (P := (borrow base c.cpu).protected) (.inr (.inl
        (caller_region_contains_offset (stackRegion c.cpu) c.stack.ram.noWrap i hi))))).trans (c.stack.read i hi)
    · intro i hi
      exact (restricted_write (oneByte (P := (borrow base c.cpu).exclusive) (.inl
        (caller_region_contains_offset (stackRegion c.cpu) c.stack.ram.noWrap i hi)))).trans (c.stack.write i hi)
  inputRead := fun p h =>
    (restricted_read (oneByte (P := (borrow base c.cpu).protected)
      (.inl (.inr (.inr (.inr (.inr (.inr h)))))))).trans (c.inputRead p h)
  exponentRead := fun p h =>
    (restricted_read (oneByte (P := (borrow base c.cpu).protected)
      (.inl (.inr (.inr (.inr (.inr (.inl h)))))))).trans (c.exponentRead p h)
  outputWrite := fun p h =>
    (restricted_write (oneByte (P := (borrow base c.cpu).exclusive) (.inr h))).trans (c.outputWrite p h)
  permissions := restricted_scope (borrow base c.cpu) c.cpu.mem
  inputValid := (pointAt_view (borrow base c.cpu) c.cpu).symm ▸ c.inputValid
  literal := by simpa only [memoryWords, view_mem, restricted_read64] using c.literal

theorem Call.internal_view {base : Addr} (c : Call base) :
    c.toInvocation.cpu = view (borrow base c.cpu) c.cpu := rfl

theorem Call.restore {base : Addr} (c : Call base) {events : List (List Access)} {out : CPU}
    (path : BorrowedSailTrace (borrow base c.toInvocation.cpu).protected
      c.toInvocation.cpu events out) :
    ∃ final, BorrowedSailTrace (borrow base c.cpu).protected c.cpu events final ∧
      out = view (borrow base c.cpu) final ∧
      ∀ p, ¬(borrow base c.cpu).exclusive p → final.mem.cells p = c.cpu.mem.cells p :=
  restore_trace (scope := borrow base c.cpu) path c.cpu c.internal_view

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (borrow base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (borrow base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

def Scheduled {base : Addr} (c : Call base) (env : c.Environment) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses
    env.schedule 0 env.machine c.cpu events next out ∧ StateAgrees next out ∧ SystemRegistersAgree env.machine next

structure ReferenceResult {base : Addr} (c : Call base) (out : CPU) : Prop where
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Crypto.RISCV64.Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  bytes : Crypto.Ed25519.FePow.RISCV64.fieldAt out (outputRegion c.cpu).base = (reference (pointAt c.cpu)).2
  shared : ∀ p, readFootprint base c.cpu p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem scheduledReference {base : Addr} (c : Call base) (env : c.Environment)
    {t : CPU} {events : List (List Access)}
    (path : BorrowedSailTrace (borrow base c.toInvocation.cpu).protected c.toInvocation.cpu events t)
    (result : EncoderResult c.toInvocation t) :
    ∃ out, Scheduled c env events out ∧ ReferenceResult c out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (borrow base c.cpu) (memoryEvent a) := by
  have rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (borrow base c.cpu) (memoryEvent a) :=
    path.accesses c.toInvocation.permissions
  obtain ⟨original, restored, viewed, frame⟩ := c.restore path
  obtain ⟨next, out, ran, board, same, machine⟩ :=
    restored.schedule env.schedule 0 c.cpu (BorrowAgreement.refl _ _) env.machine env.board env.initial
  have registers (r : Crypto.RISCV64.Reg) : out.reg r = t.reg r := by
    rw [viewed, view_register]
    unfold CPU.reg
    rw [same.registers]
  have pc : out.pc = t.pc := by rw [viewed, view_pc, same.pc]
  have bytes : Crypto.Ed25519.FePow.RISCV64.fieldAt out (outputRegion c.cpu).base =
      Crypto.Ed25519.FePow.RISCV64.fieldAt t (outputRegion c.cpu).base := by
    rw [viewed, field_view]
    exact heldField c.outputRAM.noWrap rfl (fun p hit => (same.memory p (.inr (.inr hit))).symm)
  have encoded := result.bytes
  rw [c.internal_view, pointAt_view] at encoded
  refine ⟨out, ⟨next, ran, board, machine⟩, ⟨pc.trans result.pc,
    (registers _).trans result.stack, (registers _).trans result.status,
    fun i => (registers _).trans (result.saved i), fun r h => (registers _).trans (result.platform r h),
    bytes.trans encoded, ?_⟩, rights⟩
  intro p shared
  have readonly : ¬(borrow base c.cpu).exclusive p :=
    fun h => h.elim (fun stack => c.stackShared p stack shared) (fun output => c.outputShared p output shared)
  exact (same.memory p (.inl shared)).symm.trans (frame p readonly)

theorem actual_reference {base : Addr} (c : Call base) (env : c.Environment) :
    ∃ out events, Scheduled c env events out ∧ events.length ≤ instructionBound ∧ ReferenceResult c out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (borrow base c.cpu) (memoryEvent a) := by
  obtain ⟨t, events, path, bound, result, _⟩ := serialEncoder c.toInvocation c.addressAlignment
  obtain ⟨out, ran, reference, rights⟩ := scheduledReference c env path result
  exact ⟨out, events, ran, bound, reference, rights⟩

end Crypto.Ed25519.PointEncode.RISCV64
