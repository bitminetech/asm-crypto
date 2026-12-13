import Proofs.BlsG2Compress.RISCVAffine

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_subset)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

local notation "AffinePath" => Crypto.BlsG2Affine.RISCV64.Native
local notation "AffineSerial" => Crypto.BlsG2Affine.RISCV64.SerialResult

private theorem inverse_perm {base : Addr} {c : Crypto.BlsFp2Inverse.RISCV64.Invocation base}
    {s t : CPU} {events} (path : Crypto.BlsFp2Inverse.RISCV64.Native c s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | empty => rfl
  | segment _ _ run => exact Crypto.BlsFp2Inverse.RISCV64.segment_permissions run p
  | inverse _ _ run => exact Crypto.BlsFpInverse.RISCV64.Standard.native_permissions run p
  | append _ _ first last => exact last.trans first

private theorem inverse_access {base : Addr} {c : Crypto.BlsFp2Inverse.RISCV64.Invocation base}
    {s t : CPU} {events} (path : Crypto.BlsFp2Inverse.RISCV64.Native c s events t)
    (a : Access) (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | empty => exact grant
  | segment _ _ run => exact Crypto.BlsFp2Inverse.RISCV64.permitted_after run a grant
  | inverse _ _ run => exact Crypto.BlsFpInverse.RISCV64.Standard.native_preserves_access run a grant
  | append _ _ first last => exact last (first grant)

private theorem affine_perm {base : Addr} {c : Crypto.BlsG2Affine.RISCV64.Invocation base} {s t : CPU}
    {events} (run : AffinePath c s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ _ path => exact Crypto.BlsFp2Inverse.RISCV64.segment_permissions path p
  | inverse _ _ _ _ path => exact inverse_perm path p
  | append _ _ first last => exact last.trans first

private theorem affine_allowed {base : Addr} {c : Crypto.BlsG2Affine.RISCV64.Invocation base} {s t : CPU}
    {events} (run : AffinePath c s events t) (a : Access) (permits : a.permitted s.mem = true) :
    a.permitted t.mem = true := by
  induction run with
  | nil => exact permits
  | segment _ _ path => exact Crypto.BlsFp2Inverse.RISCV64.permitted_after path a permits
  | inverse _ _ _ _ path => exact inverse_access path a permits
  | append _ _ first last => exact last (first permits)

theorem affine_context {base : Addr} (c : Invocation base) {s : CPU} {events}
    (run : AffinePath (affineInvocation c) (affineEntry c.cpu) events s)
    (serial : AffineSerial (affineInvocation c) s) : Context c s := by
  have before := affine_entry c
  have geometry := affine_regions c
  have perms := affine_perm run
  have saved := serial.frame
  rw [affineInvocation_cpu] at saved
  have memory (p : Addr) (held : ¬(scope base c.cpu).exclusive p) : s.mem.cells p = (affineEntry c.cpu).mem.cells p := by
    apply saved p
    · rw [geometry.2.2]
      exact fun h => held (.inr (regionSlice_inside _ 0 1648 (frame_valid c) (by change 0 + 1648 ≤ 1968; decide) p h))
    · rw [geometry.2.1]
      exact fun h => held (.inr (regionSlice_inside _ 1648 192 (frame_valid c) (by change 1648 + 192 ≤ 1968; decide) p h))
  refine ⟨?_, ?_, fun p => (perms p).trans (before.permission p),
    fun a h => affine_allowed run a (before.allowed a h), ?_, ?_⟩
  · intro i off fits
    let p := i.address base c.cpu + BitVec.ofNat 64 off
    have inside : codeMember base c.cpu p := ⟨i, caller_region_contains_offset _ (c.validCode i) off (by
      change off < byteLength i.bytes + 2
      omega)⟩
    have kept := memory p (fun w => c.noCodeWrite p w inside)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ kept)).trans (before.loaded i off fits)
  · intro i
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm perms (·.x)]
    exact before.executable i
  · intro p held
    exact (memory p (fun w => c.noConstantWrite p w held)).trans (before.constants p held)
  · intro p held
    have away : ¬(scope base c.cpu).exclusive p := fun wrote => wrote.elim
      (fun out => c.disjoint p ⟨held, out⟩) (fun stack => c.stackInput p ⟨stack, held⟩)
    exact (memory p away).trans (before.input p held)

structure SamePublic (a b : CPU) : Prop where
  stack : a.reg 2#5 = b.reg 2#5
  input : (input a).base = (input b).base
  output : (output a).base = (output b).base
  returnAddress : a.reg 1#5 = b.reg 1#5

def coordinateValue (s : CPU) (p : Addr) : Crypto.BlsFp6Mul.Pair :=
  ((readLimbs s.mem p).value, (readLimbs s.mem (p + 48#64)).value)

structure AfterAffine (base : Addr) (origin out : CPU) : Prop where
  cursor : Cursor base origin out 74
  mask : out.reg 19#5 = (headEnd origin).reg 19#5
  pointValue : (coordinateValue out (affineArea origin).base,
    coordinateValue out (affineY origin).base) =
    Crypto.BlsG2Affine.reference (point origin)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = (affineEntry origin).reg r
  unchanged : ∀ p, ¬(regionSlice (frame origin) 0 1840).Contains p →
    out.mem.cells p = (affineEntry origin).mem.cells p

attribute [local irreducible] affineInvocation affineEntry headEnd

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4200000 in
private theorem affine_result {base : Addr} (c : Invocation base) {out : CPU}
    (result : AffineSerial (affineInvocation c) out) : AfterAffine base c.cpu out := by
  have en := affine_entered c
  have ready := head_cursor c
  have src : (affineEntry c.cpu).reg 10#5 = (input c.cpu).base := en.first.trans ready.input
  have val := result.value
  have returns := result.returns
  have sp := result.stack
  have regs := result.regs
  have memory := result.frame
  rw [affineInvocation_cpu] at val returns sp regs memory
  rw [affine_point c (affine_entry c) src] at val
  have coord0 : (affineArea c.cpu).base = (affineEntry c.cpu).reg 11#5 := by
    rw [affine_area_eq, en.second]
    exact ready.stack.symm
  have coord1 : (affineY c.cpu).base = (affineEntry c.cpu).reg 11#5 + 96#64 := by
    rw [affine_y_eq, en.second]
    exact congrArg (· + 96#64) ready.stack.symm
  refine ⟨⟨returns.trans en.link, sp.trans (en.stack.trans ready.stack), ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (regs 9#5 (by decide +kernel)).trans (en.input.trans ready.input)
  · exact (regs 18#5 (by decide +kernel)).trans (en.output.trans ready.output)
  · exact (regs 19#5 (by decide +kernel)).trans en.mask
  · rw [coord0, coord1]
    change (coordinateValue out ((affineEntry c.cpu).reg 11#5 + 0#64),
      coordinateValue out ((affineEntry c.cpu).reg 11#5 + 96#64)) = _ at val
    simpa only [BitVec.add_zero] using val
  · intro r h
    exact regs r ((show ∀ r ∈ ([3#5, 4#5] : List Reg), r ∈ Crypto.BlsG2Affine.RISCV64.AbiRegs by decide +kernel) r h)
  · intro p apart
    apply memory p
    · rw [(affine_regions c).2.2]
      exact fun h => apart (regionSlice_subset _ 0 1648 0 1840 (frame_valid c) (by decide) (by decide)
        (by change 1840 ≤ 1968; decide) p h)
    · rw [(affine_regions c).2.1]
      exact fun h => apart (regionSlice_subset _ 1648 192 0 1840 (frame_valid c) (by decide) (by decide)
        (by change 1840 ≤ 1968; decide) p h)

theorem affine_pair {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ Crypto.BlsG2Affine.RISCV64.instructionBound ∧
      AffinePath (affineInvocation a) (affineEntry a.cpu) events outA ∧
      AffinePath (affineInvocation b) (affineEntry b.cpu) events outB ∧
      AfterAffine base a.cpu outA ∧ AfterAffine base b.cpu outB ∧ Context a outA ∧ Context b outB := by
  have aa := affine_entered a
  have bb := affine_entered b
  have curA := head_cursor a
  have curB := head_cursor b
  have sp : (headEnd a.cpu).reg 2#5 = (headEnd b.cpu).reg 2#5 := by rw [curA.stack, curB.stack, same.stack]
  have src : (headEnd a.cpu).reg 9#5 = (headEnd b.cpu).reg 9#5 := by rw [curA.input, curB.input, same.input]
  have pub : Crypto.BlsG2Affine.RISCV64.Public (affineInvocation a).cpu (affineInvocation b).cpu := by
    rw [affineInvocation_cpu, affineInvocation_cpu]
    exact ⟨aa.first.trans (src.trans bb.first.symm), aa.second.trans (sp.trans bb.second.symm),
      aa.stack.trans (sp.trans bb.stack.symm), aa.link.trans bb.link.symm⟩
  obtain ⟨outA, outB, events, bound, runA, runB, serialA, serialB⟩ :=
    Crypto.BlsG2Affine.RISCV64.paired (affineInvocation a) (affineInvocation b) pub
  rw [affineInvocation_cpu] at runA runB
  exact ⟨_, _, _, bound, runA, runB, affine_result a serialA, affine_result b serialB,
    affine_context a runA serialA, affine_context b runB serialB⟩

private theorem affine_schedule_transport {x y : BorrowScope} (scopeEq : x = y)
    (env : Crypto.RISCV64.MemorySchedule y.protected) (base : Addr) (tick : Nat)
    {m final : Machine} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsG2Affine.RISCV64.SailPath (scopeEq.symm ▸ env) base tick m s events final t) :
    Crypto.BlsG2Affine.RISCV64.SailPath env base tick m s events final t := by
  subst y
  exact run

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem affine_retire {base : Addr} (c : Invocation base) {t current : CPU} {events : List (List Access)}
    (path : AffinePath (affineInvocation c) (affineEntry c.cpu) events t)
    (env : c.Environment) (tick : Nat) (same : BorrowAgreement (scope base c.cpu).protected (affineEntry c.cpu) current)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ final out, Crypto.BlsG2Affine.RISCV64.SailPath env.schedule (inverseAddress base) tick machine current events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧ BorrowAgreement (scope base c.cpu).protected t out := by
  let child := affineInvocation c
  have narrowed : child.ambient = scope base c.cpu := affineInvocation_scope c
  let schedule : Crypto.RISCV64.MemorySchedule child.ambient.protected := narrowed.symm ▸ env.schedule
  have keep : ∀ p, child.ambient.protected p → RAMWindow p 1 := by rw [affineInvocation_scope]; exact env.ram
  have agree : BorrowAgreement child.ambient.protected child.cpu current := by
    rw [affineInvocation_scope, affineInvocation_cpu]
    exact same
  have lift : AffinePath child child.cpu events t := by rw [affineInvocation_cpu]; exact path
  obtain ⟨m, out, retired, together, platform, afterward⟩ := lift.scheduled schedule keep tick board state agree
  have inverse : Crypto.BlsG2Affine.RISCV64.inverseBase child.cpu = inverseAddress base := by
    unfold Crypto.BlsG2Affine.RISCV64.inverseBase Crypto.BlsG2Affine.RISCV64.anchor inverseAddress
    rw [child.pc]
  refine ⟨m, out, ?_, together, platform, ?_⟩
  · rw [inverse] at retired
    exact affine_schedule_transport narrowed env.schedule _ _ retired
  · rw [narrowed] at afterward
    exact afterward

end Crypto.BlsG2Compress.RISCV64
