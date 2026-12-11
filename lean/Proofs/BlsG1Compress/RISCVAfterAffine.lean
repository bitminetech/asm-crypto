import Proofs.BlsG1Compress.RISCVAffine

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_subset)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

local notation "AffinePath" => Crypto.BlsG1Affine.RISCV64.Native
local notation "AffineSerial" => Crypto.BlsG1Affine.RISCV64.SerialResult

private theorem leaf_permissions {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {code : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
    (run : Crypto.Poly1305.RISCV64.Replay bytes base s code events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | step _ _ _ ih => exact ih.trans (Crypto.Poly1305.RISCV64.Op.permissions _ _ p)

private theorem affine_perm {base : Addr} {c : Crypto.BlsG1Affine.RISCV64.Invocation base} {s t : CPU}
    {events} (run : AffinePath c s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ _ path => exact Crypto.BlsFp2Inverse.RISCV64.segment_permissions path p
  | inverse _ _ _ _ path =>
    cases path with
    | call _ _ powered tail => exact (leaf_permissions tail p).trans (powered.permission p)
  | multiply _ _ path => exact leaf_permissions path p
  | append _ _ first last => exact last.trans first

private theorem core_preserves_access {bytes : List (Array UInt8)} {base : Addr}
    {s t : CPU} {ops : List Crypto.Poly1305.RISCV64.Op} {trace : List (List Access)}
    (path : Crypto.Poly1305.RISCV64.Replay bytes base s ops trace t) (a : Access)
    (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | nil => exact grant
  | step _ _ _ ih => exact ih (Crypto.AES128CTR.RISCV64.Op.permitted_after (.core _) _ a grant)

private theorem power_op_preserves_access (op : Crypto.BlsFpPow.RISCV64.Op) (s : CPU)
    (a : Access) (grant : a.permitted s.mem = true) : a.permitted (op.step s).mem = true := by
  cases op with
  | core i => exact Crypto.AES128CTR.RISCV64.Op.permitted_after (.core i) s a grant
  | shiftNibble => exact grant
  | branchSigned direction disp =>
    have eq : ((Crypto.BlsFpPow.RISCV64.Op.branchSigned direction disp).step s).mem = s.mem := by
      change (if Crypto.RISCV64.SailPort.branchTaken (Crypto.BlsFpPow.RISCV64.Op.branchCode direction) (s.reg 19) (s.reg 0)
        then {s with pc := s.pc + disp.signExtend 64} else s.advance 4).mem = s.mem
      split <;> rfl
    rw [eq]
    exact grant

private theorem power_wrapper_preserves_access {base : Addr} {s t : CPU} {trace : List (List Access)}
    (path : Crypto.BlsFpPow.RISCV64.Standard.Serial base s trace t) (a : Access)
    (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | nil => exact grant
  | @step s out op off tail decoded pc loaded placement ops rest ih =>
    exact ih (power_op_preserves_access op s a grant)


private theorem power_preserves_access {base : Addr} {s t : CPU} {trace : List (List Access)}
    (path : Crypto.BlsFpPow.RISCV64.Standard.Native base s trace t) (a : Access)
    (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | done => exact grant
  | wrapper front _ ih => exact ih (power_wrapper_preserves_access front a grant)
  | product _ _ front _ ih => exact ih (core_preserves_access front a grant)

private theorem inverse_preserves_access {base : Addr} {c : Crypto.BlsFpInverse.RISCV64.Standard.Invocation base}
    {events : List (List Access)} {out : CPU} (native : Crypto.BlsFpInverse.RISCV64.Standard.Native c events out)
    (a : Access) (grant : a.permitted c.cpu.mem = true) : a.permitted out.mem = true := by
  cases native with
  | call prologue power _ tail =>
    have before := core_preserves_access prologue a grant
    rw [← Crypto.BlsFpInverse.RISCV64.Standard.power_memory] at before
    exact core_preserves_access tail a (power_preserves_access power a before)

private theorem affine_allowed {base : Addr} {c : Crypto.BlsG1Affine.RISCV64.Invocation base} {s t : CPU}
    {events} (run : AffinePath c s events t) (a : Access) (permits : a.permitted s.mem = true) :
    a.permitted t.mem = true := by
  induction run with
  | nil => exact permits
  | segment _ _ path => exact Crypto.BlsFp2Inverse.RISCV64.permitted_after path a permits
  | inverse _ _ _ _ path => exact inverse_preserves_access path a permits
  | multiply _ _ path => exact core_preserves_access path a permits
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
      exact fun h => held (.inr (regionSlice_inside _ 0 1376 (frame_valid c) (by change 0 + 1376 ≤ 1600; decide) p h))
    · rw [geometry.2.1]
      exact fun h => held (.inr (regionSlice_inside _ 1376 96 (frame_valid c) (by change 1376 + 96 ≤ 1600; decide) p h))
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

structure AfterAffine (base : Addr) (origin out : CPU) : Prop where
  cursor : Cursor base origin out 74
  mask : out.reg 19#5 = (headEnd origin).reg 19#5
  pointValue : ((readLimbs out.mem (affineX origin).base).value, (readLimbs out.mem (affineY origin).base).value) =
    Crypto.BlsG1Affine.reference (point origin)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = (affineEntry origin).reg r
  unchanged : ∀ p, ¬(regionSlice (frame origin) 0 1472).Contains p →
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
  have coord0 : (affineX c.cpu).base = (affineEntry c.cpu).reg 11#5 := by
    rw [affine_x_eq, en.second]
    exact ready.stack.symm
  have coord1 : (affineY c.cpu).base = (affineEntry c.cpu).reg 11#5 + 48#64 := by
    rw [affine_y_eq, en.second]
    exact congrArg (· + 48#64) ready.stack.symm
  refine ⟨⟨returns.trans en.link, sp.trans (en.stack.trans ready.stack), ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (regs 9#5 (by decide +kernel)).trans (en.input.trans ready.input)
  · exact (regs 18#5 (by decide +kernel)).trans (en.output.trans ready.output)
  · exact (regs 19#5 (by decide +kernel)).trans en.mask
  · rw [coord0, coord1]
    change ((readLimbs out.mem ((affineEntry c.cpu).reg 11#5 + 0#64)).value,
      (readLimbs out.mem ((affineEntry c.cpu).reg 11#5 + 48#64)).value) = _ at val
    simpa only [BitVec.add_zero] using val
  · intro r h
    exact regs r ((show ∀ r ∈ ([3#5, 4#5] : List Reg), r ∈ Crypto.BlsG1Affine.RISCV64.AbiRegs by decide +kernel) r h)
  · intro p apart
    apply memory p
    · rw [(affine_regions c).2.2]
      exact fun h => apart (regionSlice_subset _ 0 1376 0 1472 (frame_valid c) (by decide) (by decide)
        (by change 1472 ≤ 1600; decide) p h)
    · rw [(affine_regions c).2.1]
      exact fun h => apart (regionSlice_subset _ 1376 96 0 1472 (frame_valid c) (by decide) (by decide)
        (by change 1472 ≤ 1600; decide) p h)

theorem affine_pair {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ Crypto.BlsG1Affine.RISCV64.instructionBound ∧
      AffinePath (affineInvocation a) (affineEntry a.cpu) events outA ∧
      AffinePath (affineInvocation b) (affineEntry b.cpu) events outB ∧
      AfterAffine base a.cpu outA ∧ AfterAffine base b.cpu outB ∧ Context a outA ∧ Context b outB := by
  have aa := affine_entered a
  have bb := affine_entered b
  have curA := head_cursor a
  have curB := head_cursor b
  have sp : (headEnd a.cpu).reg 2#5 = (headEnd b.cpu).reg 2#5 := by rw [curA.stack, curB.stack, same.stack]
  have src : (headEnd a.cpu).reg 9#5 = (headEnd b.cpu).reg 9#5 := by rw [curA.input, curB.input, same.input]
  have pub : Crypto.BlsG1Affine.RISCV64.Public (affineInvocation a).cpu (affineInvocation b).cpu := by
    rw [affineInvocation_cpu, affineInvocation_cpu]
    exact ⟨aa.first.trans (src.trans bb.first.symm), aa.second.trans (sp.trans bb.second.symm),
      aa.stack.trans (sp.trans bb.stack.symm), aa.link.trans bb.link.symm⟩
  obtain ⟨outA, outB, events, bound, runA, runB, serialA, serialB⟩ :=
    Crypto.BlsG1Affine.RISCV64.paired (affineInvocation a) (affineInvocation b) pub
  rw [affineInvocation_cpu] at runA runB
  exact ⟨_, _, _, bound, runA, runB, affine_result a serialA, affine_result b serialB,
    affine_context a runA serialA, affine_context b runB serialB⟩

theorem affine_schedule_transport {x y : BorrowScope} (scopeEq : x = y)
    (env : Crypto.RISCV64.MemorySchedule y.protected) (base : Addr) (tick : Nat)
    {m final : Machine} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsG1Affine.RISCV64.SailPath (scopeEq.symm ▸ env) base tick m s events final t) :
    Crypto.BlsG1Affine.RISCV64.SailPath env base tick m s events final t := by
  subst y
  exact run

end Crypto.BlsG1Compress.RISCV64
