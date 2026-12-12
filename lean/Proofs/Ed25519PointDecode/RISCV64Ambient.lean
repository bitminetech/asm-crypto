import Proofs.Ed25519PointDecode.RISCV64Paired
import Proofs.Ed25519FePow.RISCV64FreshAmbient

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt field_view)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restricted_scope restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)
open Crypto.Ed25519.PointEncode.ARM64 (slice_valid slice_inside)

structure CallerGeometry (base : Addr) (root : BorrowScope) (s : CPU) : Prop where
  baseAligned : base.toNat % 8 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackFits : 736 ≤ (s.reg 2#5).toNat
  stack : Crypto.Ed25519.FePow.RISCV64.ByteArea s (storageArea s).base 736
  input : RAMWindow (inputArea s).base 32
  inputAligned : (inputArea s).base.toNat % 8 = 0
  inputRead : ∀ p, (inputArea s).Contains p → s.mem.canRead p 1 = true
  output : RAMWindow (callOutput s).base 128
  outputAligned : (callOutput s).base.toNat % 8 = 0
  outputWrite : ∀ p, (callOutput s).Contains p → s.mem.canWrite p 1 = true
  literals : ∀ off, SourceSlot (.literal off) → RAMWindow (literalArea base off).base 32
  literalRead : ∀ off, SourceSlot (.literal off) → ∀ p, (literalArea base off).Contains p → s.mem.canRead p 1 = true
  exactLiterals : ∀ off, SourceSlot (.literal off) →
    fieldAt s (literalArea base off).base = literalValue fieldOperations off
  linked : LinkedFields base s
  stackInput : (storageArea s).Disjoint (inputArea s)
  stackOutput : (storageArea s).Disjoint (callOutput s)
  inputOutput : (inputArea s).Disjoint (callOutput s)
  stackCode : ∀ code ∈ linkedAreas base, (storageArea s).Disjoint code
  outputCode : ∀ code ∈ linkedAreas base, (callOutput s).Disjoint code
  stackLiteral : ∀ off, SourceSlot (.literal off) → (storageArea s).Disjoint (literalArea base off)
  outputLiteral : ∀ off, SourceSlot (.literal off) → (callOutput s).Disjoint (literalArea base off)
  protection : ∀ p, root.protected p → RAMWindow p 1
  stackScope : ∀ p, (storageArea s).Contains p → root.exclusive p
  outputScope : ∀ p, (callOutput s).Contains p → root.exclusive p
  inputScope : ∀ p, (inputArea s).Contains p → root.shared p
  literalScope : ∀ off, SourceSlot (.literal off) → ∀ p, (literalArea base off).Contains p → root.shared p
  codeScope : ∀ code ∈ linkedAreas base, ∀ p, code.Contains p → root.shared p

private theorem clipText {sc : BorrowScope} {s : CPU} {address : Addr} {n : Nat}
    {image : List (Array UInt8)} (text : CallerText image address n s)
    (held : ∀ i < n, sc.protected (address + BitVec.ofNat 64 i)) : CallerText image address n (view sc s) := by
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
set_option maxHeartbeats 2400000 in
theorem CallerGeometry.viewed {base : Addr} {scope : BorrowScope} {s : CPU}
    (g : CallerGeometry base scope s) : DecoderGeometry base scope (view scope s) where
  baseAligned := g.baseAligned
  stackAligned := g.stackAligned
  stackFits := g.stackFits
  stack := by
    refine ⟨g.stack.ram, g.stack.aligned, ?_, ?_⟩
    · intro i hi
      exact (restricted_read (oneByte (P := scope.protected) (.inr
        (g.stackScope _ (caller_region_contains_offset (storageArea s) g.stack.ram.noWrap i hi))))).trans (g.stack.read i hi)
    · intro i hi
      exact (restricted_write (oneByte (P := scope.exclusive)
        (g.stackScope _ (caller_region_contains_offset (storageArea s) g.stack.ram.noWrap i hi)))).trans (g.stack.write i hi)
  input := g.input
  inputAligned := g.inputAligned
  inputRead := fun p hit => (restricted_read (oneByte (P := scope.protected) (.inl (g.inputScope p hit)))).trans
    (g.inputRead p hit)
  output := g.output
  outputAligned := g.outputAligned
  outputWrite := fun p hit => (restricted_write (oneByte (P := scope.exclusive) (g.outputScope p hit))).trans (g.outputWrite p hit)
  literals := g.literals
  literalRead := fun off kind p hit => (restricted_read (oneByte (P := scope.protected) (.inl (g.literalScope off kind p hit)))).trans
    (g.literalRead off kind p hit)
  exactLiterals := by intro off kind; rw [field_view]; exact g.exactLiterals off kind
  linked := by
    have code {addr : Addr} {n : Nat} {image : List (Array UInt8)}
        (t : CallerText image addr n s) (included : (⟨addr, n⟩ : Region) ∈ linkedAreas base) :
        CallerText image addr n (view scope s) :=
      clipText t (fun i hi => .inl (g.codeScope _ included _ (caller_region_contains_offset ⟨addr, n⟩ t.ram.noWrap i hi)))
    refine ⟨code g.linked.wrapper ?_, code g.linked.addition ?_, code g.linked.subtraction ?_,
      code g.linked.freeze ?_, code g.linked.multiplication ?_, code g.linked.power ?_⟩ <;>
      simp only [linkedAreas, List.mem_cons, List.mem_singleton, true_or, or_true]
  stackInput := g.stackInput
  stackOutput := g.stackOutput
  inputOutput := g.inputOutput
  stackCode := g.stackCode
  outputCode := g.outputCode
  stackLiteral := g.stackLiteral
  outputLiteral := g.outputLiteral
  rights := restricted_scope scope s.mem
  protection := g.protection
  stackScope := g.stackScope
  outputScope := g.outputScope


open PointEncode (Encoding)
open Crypto.Ed25519.FePow.RISCV64 (restore_trace)
open Crypto.Ed25519.PointEncode.RISCV64 (heldField)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restrictPerm)

private theorem exactOwnedCell {sc : BorrowScope} (m : Crypto.RISCV64.Memory) (p : Addr)
    (held : sc.exclusive p) : (restrictMem sc m).cells p = m.cells p := by
  classical
  unfold restrictMem
  cases h : m.cells p with
  | none => simp [h]
  | some cell =>
    rcases cell with ⟨perm, data⟩
    cases perm with
    | none => simp [restrictPerm, h, BorrowScope.protected, held]
    | some flags => cases flags <;> simp [restrictPerm, h, BorrowScope.protected, held]

structure AmbientResult (scope : BorrowScope) (s out : CPU)
    (result : Option (Encoding × Encoding × Encoding × Encoding)) : Prop where
  pc : out.pc = s.reg 1#5 &&& ~~~(1#64)
  status : out.reg 10#5 = if result.isSome then 0#64 else 5#64
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  point : ∀ x y, result.map (fun a => (a.1, a.2.1)) = some (x, y) → SuccessfulPoint s out (s.reg 11#5) x y
  frame : ∀ p, scope.protected p → ¬(storageArea s).Contains p →
    (result.isNone ∨ ¬(callOutput s).Contains p) → out.mem.cells p = s.mem.cells p

private def idle (P : Addr → Prop) : MemorySchedule P := ⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
attribute [local irreducible] decodeCalls in
theorem CallerGeometry.observedFromOriginal {base : Addr} {scope : BorrowScope} {s : CPU}
    (g : CallerGeometry base scope s) (pc : s.pc = base) (env : MemorySchedule scope.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ events next out, DecoderSchedule env tick m s events next out ∧ StateAgrees next out ∧
      SystemRegistersAgree m next ∧ events.length ≤ 23 * fieldStageBound + 384 ∧ AmbientResult scope s out (decodeCalls (fieldAt s (s.reg 10#5))) ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) ∧
      (∃ serial, BorrowedSailTrace scope.protected s events serial) ∧
      DecoderObservations base (view scope s) events := by
  let c := view scope s
  let sim := resumeRAM m c.mem
  have board' : ScalarBoard sim := board.replaceRAM _
  have agreement : StateAgrees sim c := resumeRAM_registers m s _ state.regs
  have sameInput : fieldAt c (c.reg 10#5) = fieldAt s (s.reg 10#5) := by
    change fieldAt (view scope s) ((view scope s).reg 10#5) = _
    rw [view_register, field_view]
  have run := g.viewed.decodeFromOriginal pc (idle _) 0 sim board' agreement
  rw [sameInput] at run
  have reschedule {events : List (List Access)} {internal model : CPU}
      (path : BorrowedSailTrace scope.protected c events internal) (leaf : BorrowAgreement scope.protected internal model) :
      ∃ next out, DecoderSchedule env tick m s events next out ∧ StateAgrees next out ∧ SystemRegistersAgree m next ∧
        (∀ r, out.reg r = model.reg r) ∧ out.pc = model.pc ∧
        (∀ p, scope.exclusive p → out.mem.cells p = model.mem.cells p) ∧
        (∀ p, scope.protected p → ¬scope.exclusive p → out.mem.cells p = s.mem.cells p) ∧
        (∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) ∧
        (∃ serial, BorrowedSailTrace scope.protected s events serial) := by
    have owned := path.accesses g.viewed.rights
    obtain ⟨serial, actualPath, vc, keeps⟩ := restore_trace path s rfl
    obtain ⟨next, out, scheduled, agrees, final, platform⟩ :=
      actualPath.schedule env tick s (BorrowAgreement.refl _ _) m board state
    have regs (r : Crypto.RISCV64.Reg) : out.reg r = model.reg r := by
      have first : serial.reg r = out.reg r := by simp only [CPU.reg, final.registers]
      have last : internal.reg r = model.reg r := by simp only [CPU.reg, leaf.registers]
      exact first.symm.trans ((congrArg (fun a : CPU => a.reg r) vc).symm.trans last)
    refine ⟨next, out, scheduled, agrees, platform, regs, final.pc.symm.trans ((congrArg CPU.pc vc).symm.trans leaf.pc), ?_, ?_, owned, ⟨serial, actualPath⟩⟩
    · intro p held
      have clipped := exactOwnedCell serial.mem p held
      exact (final.memory p (.inr held)).symm.trans (clipped.symm.trans ((congrArg (fun a : CPU => a.mem.cells p) vc).symm.trans
        (leaf.memory p (.inr held))))
    · exact fun p held untouched => (final.memory p held).symm.trans (keeps p untouched)
  cases result : decodeCalls (fieldAt s (s.reg 10#5)) with
  | none =>
    rw [result, NativeResult] at run
    obtain ⟨events, modelMachine, model, _, _, _, count, ⟨internal, path, leaf⟩, exit, status, stack, saved, frame, observed⟩ := run.scheduled
    obtain ⟨next, out, ran, agrees, platform, regs, pc', exclusive, shared, owned, serial⟩ := reschedule path leaf
    refine ⟨events, next, out, ran, agrees, platform, count, ⟨pc'.trans exit, (regs _).trans status, (regs _).trans stack,
      fun i => (regs _).trans (saved i), by simp, ?_⟩, owned, serial, observed⟩
    intro p held outside _
    by_cases write : scope.exclusive p
    · exact (exclusive p write).trans ((frame p held outside).trans (exactOwnedCell s.mem p write))
    · exact shared p held write
  | some point =>
    obtain ⟨x, y, z, t⟩ := point
    rw [result, NativeResult] at run
    obtain ⟨events, modelMachine, model, _, _, _, count, ⟨internal, path, leaf⟩, value, frame, observed⟩ := run.scheduled
    obtain ⟨next, out, ran, agrees, platform, regs, pc', exclusive, shared, owned, serial⟩ := reschedule path leaf
    have coord (off : Nat) (fit : off + 32 ≤ 128) :
        fieldAt out (s.reg 11#5 + BitVec.ofNat 64 off) = fieldAt model (s.reg 11#5 + BitVec.ofNat 64 off) := by
      apply heldField (slice_valid g.output.noWrap fit (by decide)) rfl
      intro p inField
      exact exclusive p (g.outputScope p (slice_inside g.output.noWrap fit (by decide) p inField))
    have first : fieldAt out (s.reg 11#5) = fieldAt model (s.reg 11#5) := by
      simpa only [BitVec.add_zero] using coord 0 (by decide)
    have success : SuccessfulPoint s out (s.reg 11#5) x y :=
      ⟨pc'.trans value.pc, (regs _).trans value.status, (regs _).trans value.sp,
        fun i => (regs _).trans (value.saved i), first.trans value.abscissa,
        (coord 32 (by decide)).trans value.ordinate, (coord 64 (by decide)).trans value.projectiveOne,
        (coord 96 (by decide)).trans value.product⟩
    refine ⟨events, next, out, ran, agrees, platform, count,
      ⟨success.pc, success.status, success.sp, success.saved, ?_, ?_⟩, owned, serial, observed⟩
    · intro u v h
      cases h
      exact success
    · intro p held outside allowed
      have off : ¬(callOutput s).Contains p := allowed.resolve_left (by simp)
      by_cases write : scope.exclusive p
      · exact (exclusive p write).trans ((frame p held outside off).trans (exactOwnedCell s.mem p write))
      · exact shared p held write

theorem CallerGeometry.decodeFromOriginal {base : Addr} {scope : BorrowScope} {s : CPU}
    (g : CallerGeometry base scope s) (pc : s.pc = base) (env : MemorySchedule scope.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ events next out, DecoderSchedule env tick m s events next out ∧ StateAgrees next out ∧
      SystemRegistersAgree m next ∧ events.length ≤ 23 * fieldStageBound + 384 ∧
      AmbientResult scope s out (decodeCalls (fieldAt s (s.reg 10#5))) ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) ∧
      (∃ serial, BorrowedSailTrace scope.protected s events serial) := by
  obtain ⟨events, next, out, ran, agrees, sys, count, result, owned, serial, _⟩ :=
    g.observedFromOriginal pc env tick m board state
  exact ⟨events, next, out, ran, agrees, sys, count, result, owned, serial⟩

theorem CallerGeometry.pairedPublic {base : Addr} {aScope bScope : BorrowScope} {s t : CPU}
    (a : CallerGeometry base aScope s) (b : CallerGeometry base bScope t)
    (pcA : s.pc = base) (pcB : t.pc = base) (same : SamePublic s t)
    (left : MemorySchedule aScope.protected) (right : MemorySchedule bScope.protected) (i j : Nat)
    (m n : Machine) (boardM : ScalarBoard m) (boardN : ScalarBoard n)
    (viewM : StateAgrees m s) (viewN : StateAgrees n t) :
    ∃ events leftMachine leftOut rightMachine rightOut,
      DecoderSchedule left i m s events leftMachine leftOut ∧
      DecoderSchedule right j n t events rightMachine rightOut ∧
      StateAgrees leftMachine leftOut ∧ StateAgrees rightMachine rightOut ∧
      SystemRegistersAgree m leftMachine ∧ SystemRegistersAgree n rightMachine := by
  obtain ⟨seenA, endA, outA, ranA, modelA, systemA, _, _, _, _, traceA⟩ :=
    a.observedFromOriginal pcA left i m boardM viewM
  obtain ⟨seenB, endB, outB, ranB, modelB, systemB, _, _, _, _, traceB⟩ :=
    b.observedFromOriginal pcB right j n boardN viewN
  have publicView : SamePublic (view aScope s) (view bScope t) := by
    refine ⟨same.stack, same.input, same.output, same.link, ?_⟩
    rw [← referenceEncoding, ← referenceEncoding, view_register, view_register, field_view, field_view]
    exact (referenceEncoding _).trans (same.encoding.trans (referenceEncoding _).symm)
  have events := traceA.paired traceB (a.viewed.rangeInvocation pcA) (b.viewed.rangeInvocation pcB) publicView
  exact ⟨seenA, endA, outA, endB, outB, ranA, events.symm ▸ ranB, modelA, modelB, systemA, systemB⟩

theorem CallerGeometry.pairedAmbient {base : Addr} {scope : BorrowScope} {s t : CPU}
    (c : CallerGeometry base scope s) (pc : s.pc = base) (same : BorrowAgreement scope.protected s t)
    (left right : MemorySchedule scope.protected) (a b : Nat)
    (m n : Machine) (boardM : ScalarBoard m) (boardN : ScalarBoard n)
    (viewM : StateAgrees m s) (viewN : StateAgrees n t) :
    ∃ events leftMachine leftOut rightMachine rightOut,
      DecoderSchedule left a m s events leftMachine leftOut ∧
      DecoderSchedule right b n t events rightMachine rightOut ∧
      SystemRegistersAgree m leftMachine ∧ SystemRegistersAgree n rightMachine := by
  obtain ⟨events, leftMachine, leftOut, accepted, _, sys, _, _, _, serial, path⟩ :=
    c.decodeFromOriginal pc left a m boardM viewM
  obtain ⟨rightMachine, rightOut, scheduled, _, _, sys'⟩ := path.schedule right b t same n boardN viewN
  exact ⟨events, leftMachine, leftOut, rightMachine, rightOut, accepted, scheduled, sys, sys'⟩

end Crypto.Ed25519.PointDecode.RISCV64
