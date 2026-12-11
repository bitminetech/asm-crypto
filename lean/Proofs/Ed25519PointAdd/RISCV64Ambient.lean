import Proofs.Ed25519PointAdd.RISCV64Result

namespace Crypto.Ed25519.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction)

open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea field_view restore_trace)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Ed25519.PointDouble (fromBytes)
open Crypto.Ed25519.PointEncode (WellFormed fields)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restricted_scope restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)

/-- Only the borrowed regions require grants in the original machine. -/
structure Call (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  aligned : base.toNat % 8 = 0
  text : CallerText instructions base 502 cpu
  child : ∀ op, CallerText (childInstructions op) (childBase base op) (childRegion base op).bytes cpu
  stack : ByteArea cpu (stackRegion cpu).base 752
  stackFits : 752 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  inputRAM : RAMWindow (inputRegion cpu).base 128
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  rightRAM : RAMWindow (rightRegion cpu).base 128
  rightAligned : (rightRegion cpu).base.toNat % 8 = 0
  rightRead : ∀ p, (rightRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  coefficientRAM : RAMWindow (coefficientRegion base).base 32
  coefficientRead : ∀ p, (coefficientRegion base).Contains p → cpu.mem.canRead p 1 = true
  coefficientLoaded : ∀ i : Fin 32,
    UInt8.ofBitVec (cpu.mem.read8 ((coefficientRegion base).base + BitVec.ofNat 64 i.val)) =
      coefficientBytes[i.val]!
  outputRAM : RAMWindow (outputRegion cpu).base 128
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  returnEven : (cpu.reg 1#5).toNat % 2 = 0
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬shared base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬shared base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  inputValid : WellFormed (input cpu)
  rightValid : WellFormed (rightInput cpu)

private theorem pointAt_view (sc : BorrowScope) (s : CPU) (address : Addr) :
    pointAt (view sc s) address = pointAt s address := by
  unfold pointAt
  congr 1
  funext i
  simp only [view_mem, restricted_read8]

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

set_option maxRecDepth 10000 in
noncomputable def Call.toInvocation {base : Addr} (c : Call base) : Invocation base where
  cpu := view (borrow base c.cpu) c.cpu
  entry := c.entry
  aligned := c.aligned
  stackFits := c.stackFits
  stackAligned := c.stackAligned
  inputRAM := c.inputRAM
  inputAligned := c.inputAligned
  rightRAM := c.rightRAM
  rightAligned := c.rightAligned
  coefficientRAM := c.coefficientRAM
  outputRAM := c.outputRAM
  outputAligned := c.outputAligned
  returnEven := c.returnEven
  stackShared := c.stackShared
  outputShared := c.outputShared
  stackOutput := c.stackOutput
  text := clip_text c.text (fun i hi => .inl (.inl
    (caller_region_contains_offset (instructionRegion base) c.text.ram.noWrap i hi)))
  child := fun op => clip_text (c.child op) (fun i hi => by
    refine .inl (.inr (.inl ⟨op, ?_⟩))
    have addr : (childRegion base op).base = childBase base op := by cases op <;> rfl
    have extent : (childRegion base op).Valid := by
      unfold Region.Valid
      rw [addr]
      exact (c.child op).ram.noWrap
    rw [← addr]
    exact caller_region_contains_offset _ extent i hi)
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
      (.inl (.inr (.inr (.inl h)))))).trans (c.inputRead p h)
  rightRead := fun p h =>
    (restricted_read (oneByte (P := (borrow base c.cpu).protected)
      (.inl (.inr (.inr (.inr (.inl h))))))).trans (c.rightRead p h)
  coefficientRead := fun p h =>
    (restricted_read (oneByte (P := (borrow base c.cpu).protected)
      (.inl (.inr (.inr (.inr (.inr h))))))).trans (c.coefficientRead p h)
  coefficientLoaded := fun i => by simpa only [view_mem, restricted_read8] using c.coefficientLoaded i
  outputWrite := fun p h =>
    (restricted_write (oneByte (P := (borrow base c.cpu).exclusive) (.inr h))).trans (c.outputWrite p h)
  permissions := restricted_scope (borrow base c.cpu) c.cpu.mem
  inputValid := (pointAt_view (borrow base c.cpu) c.cpu (inputRegion c.cpu).base).symm ▸ c.inputValid
  rightValid := (pointAt_view (borrow base c.cpu) c.cpu (rightRegion c.cpu).base).symm ▸ c.rightValid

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
  coordinates : (fields (output c.cpu out)).point = Crypto.Ed25519.PublicKey.add (fields (input c.cpu)).point (fields (rightInput c.cpu)).point
  valid : WellFormed (output c.cpu out)
  affine : (fromBytes (output c.cpu out)).affine =
    affineAdd (fromBytes (input c.cpu)).affine.1 (fromBytes (input c.cpu)).affine.2
      (fromBytes (rightInput c.cpu)).affine.1 (fromBytes (rightInput c.cpu)).affine.2
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  sharedCells : ∀ p, shared base c.cpu p → out.mem.cells p = c.cpu.mem.cells p

theorem scheduledResult {base : Addr} (c : Call base) (env : c.Environment)
    {t : CPU} {events : List (List Access)}
    (path : BorrowedSailTrace (borrow base c.toInvocation.cpu).protected c.toInvocation.cpu events t)
    (result : SerialResult c.toInvocation t) :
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
  have bytes : output c.cpu out = output c.toInvocation.cpu t := by
    change pointAt out (outputRegion c.cpu).base = pointAt t (outputRegion c.cpu).base
    rw [viewed, pointAt_view]
    apply Vector.ext
    intro j hj
    simp only [pointAt, Vector.getElem_ofFn]
    have home := caller_region_contains_offset (outputRegion c.cpu) c.outputRAM.noWrap j hj
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (same.memory _ (.inr (.inr home))).symm)
  have source : input c.toInvocation.cpu = input c.cpu :=
    pointAt_view _ _ _
  have coords := result.coordinates
  have right : rightInput c.toInvocation.cpu = rightInput c.cpu := pointAt_view _ _ _
  rw [source, right, ← bytes] at coords
  have geometry := layout_result c.inputValid c.rightValid coords
  refine ⟨out, ⟨next, ran, board, machine⟩, ⟨coords, geometry.1, geometry.2, pc.trans result.link,
    (registers _).trans result.stack, (registers _).trans result.status,
    fun i => (registers _).trans (result.saved i), fun r h => (registers _).trans (result.platform r h), ?_⟩, rights⟩
  intro p held
  have readonly : ¬(borrow base c.cpu).exclusive p :=
    fun h => h.elim (fun stack => c.stackShared p stack held) (fun output => c.outputShared p output held)
  exact (same.memory p (.inl held)).symm.trans (frame p readonly)

theorem actual_addition {base : Addr} (c : Call base) (env : c.Environment) :
    ∃ out events, Scheduled c env events out ∧ events.length ≤ 2798 ∧ ReferenceResult c out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (borrow base c.cpu) (memoryEvent a) := by
  obtain ⟨_, events, path, bound, result⟩ := serial_addition c.toInvocation
  obtain ⟨out, scheduled, reported, rights⟩ := scheduledResult c env path result
  exact ⟨out, events, scheduled, bound, reported, rights⟩

#print axioms actual_addition

end Crypto.Ed25519.PointAdd.RISCV64
