import Proofs.Ed25519Verify.RISCV64DecodeCall
import Proofs.Ed25519PointDecode.RISCV64Ambient
import Proofs.Ed25519Sign.RISCV64Trajectory

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg Instruction MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Poly1305.RISCV64 (Op execute dataEvents savedBase callerEnter
  scalar savedOffset execute_perm)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode observePolyCode_length)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_write_of_bytes)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion stackRegion_valid)
open Crypto.SHA512Block.RISCV64 (wideEnter wideFrameOp)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restricted_scope restricted_read restricted_read8 restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)
open Crypto.Ed25519.FePow.RISCV64 (restore_trace)

def rootFrame (s : CPU) : Region := stackRegion (s.reg 2#5) 2000
def savedArea (s : CPU) : Region := ⟨savedBase s, 104⟩
def rootText (base : Addr) : Region := ⟨base, extent⟩

structure CallerInput (base : Addr) (scope : BorrowScope) (s : CPU) (text : Region) : Prop where
  pc : s.pc = base
  aligned : base.toNat % 8 = 0
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  space : 2000 ≤ (s.reg 2#5).toNat
  frame : RAMWindow (rootFrame s).base 2000
  ownsStack : ∀ p, (rootFrame s).Contains p → scope.exclusive p
  stackRead : ∀ p, (rootFrame s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (rootFrame s).Contains p → s.mem.canWrite p 1 = true
  image : CallerText image base extent s
  holds : ∀ p, text.Contains p → scope.protected p
  wrapper : ∀ p, (rootText base).Contains p → text.Contains p
  codeApart : (rootFrame s).Disjoint text

set_option maxRecDepth 4096 in
theorem savedSlice (s : CPU) : regionSlice (rootFrame s) 1888 104 = savedArea s := by
  change (⟨s.reg 2#5 - 2000#64 + 1888#64, 104⟩ : Region) = ⟨s.reg 2#5 - 112#64, 104⟩
  congr 1
  bv_omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem storeCases (s : CPU) :
    dataEvents save s =
      (List.range 13).map fun i => Access.write (savedBase s + BitVec.ofNat 64 (8 * i)) .double := by
  simp (config := {decide := true}) [save, wideEnter, callerEnter, wideFrameOp, frameSlots, savedBase, savedOffset,
    dataEvents, scalar, Crypto.SHA512Block.RISCV64.scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.reg, CPU.put, CPU.advance, CPU.write, Crypto.RISCV64.Op.accesses, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem wordGranted {base scope root text} (q : CallerInput base scope root text)
    (i : Nat) (fit : i < 13) :
    let p := savedBase root + BitVec.ofNat 64 (8 * i)
    (view scope root).mem.canWrite p 8 = true ∧ RAMWindow p 8 := by
  let frame := rootFrame root
  let off := 1888 + 8 * i
  have inside : off + 8 ≤ 2000 := by dsimp [off]; omega
  have addr : savedBase root + BitVec.ofNat 64 (8 * i) = frame.base + BitVec.ofNat 64 off := by
    have h := congrArg Region.base (savedSlice root)
    change frame.base + 1888#64 = savedBase root at h
    rw [← h, BitVec.add_assoc]
    exact congrArg (frame.base + ·) (BitVec.ofNat_add _ _).symm
  change (view scope root).mem.canWrite _ 8 = true ∧ RAMWindow _ 8
  rw [addr]
  refine ⟨?_, q.frame.offset inside (by decide)⟩
  rw [view_mem, restricted_write]
  · exact Crypto.ARM64.Imported.caller_region_write _ frame q.frame.noWrap q.stackWrite off 8 inside
  · intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact q.ownsStack _ (caller_region_contains_offset frame q.frame.noWrap _ (by change _ < 2000; omega))

private theorem rootCode {base scope root text} (q : CallerInput base scope root text) :
    CallerText image base extent (view scope root) := by
  refine ⟨?_, q.image.ram, (restricted_exec ?_).trans q.image.exec, q.image.length⟩
  · intro i hi
    simpa only [view_mem, Crypto.BlsFpSqrt.ARM64.Restricted.restricted_read8] using q.image.loaded i hi
  · intro i hi
    exact q.holds _ (q.wrapper _ (caller_region_contains_offset (rootText base) q.image.ram.noWrap i hi))

open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open private executeView observesView from Proofs.Ed25519Sign.RISCV64Trajectory

theorem replayResolved {scope : BorrowScope} {current : CPU} {code : List Op}
    (path : BorrowedSailTrace scope.protected (view scope current)
      (observePolyCode code (view scope current)) (execute code (view scope current)))
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m current) :
    ∃ next out, Run env tick m current (observePolyCode code current) next out ∧ StateAgrees next out ∧
      SystemRegistersAgree m next ∧
      (∀ e ∈ observePolyCode code current, ∀ a ∈ e, CallAccess scope (memoryEvent a)) ∧
      out.pc = (execute code current).pc ∧ out.regs = (execute code current).regs ∧
      ∀ p, scope.protected p → out.mem.read8 p = (execute code current).mem.read8 p := by
  obtain ⟨serial, original, related, _⟩ := restore_trace path current rfl
  rw [observesView scope code current] at original
  obtain ⟨next, out, ran, relation, agrees, system⟩ :=
    original.schedule env.schedule tick current (BorrowAgreement.refl _ _) m board state
  rw [executeView] at related
  refine ⟨next, out, ran, relation, system, ?_, ?_, ?_, ?_⟩
  · intro e found a member
    apply path.accesses (restricted_scope scope current.mem) e _ a member
    simpa only [observesView] using found
  · exact agrees.pc.symm.trans (congrArg CPU.pc related).symm
  · exact agrees.registers.symm.trans (congrArg CPU.regs related).symm
  · intro p held
    exact (Crypto.ARM64.Imported.read8_of_cell p (agrees.memory p held)).symm.trans (by
      simpa only [view_mem, restricted_read8] using (congrArg (fun cpu : CPU => cpu.mem.read8 p) related).symm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem entry_run {base scope root text} (q : CallerInput base scope root text)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m root) :
    ∃ next out, Run env tick m root (observePolyCode save root) next out ∧ StateAgrees next out ∧
      SystemRegistersAgree m next ∧
      (∀ e ∈ observePolyCode save root, ∀ a ∈ e, CallAccess scope (memoryEvent a)) ∧
      out.pc = (entered root).pc ∧ out.regs = (entered root).regs ∧
      ∀ p, scope.protected p → out.mem.read8 p = (entered root).mem.read8 p := by
  let small := view scope root
  have pc : small.pc = base := q.pc
  have even : small.pc.toNat % 2 = 0 := by rw [pc]; have := q.aligned; omega
  have access : ∀ a ∈ dataEvents save small, a.permitted small.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    intro a h
    rw [storeCases] at h
    obtain ⟨i, item, rfl⟩ := List.mem_map.mp h
    have wf := wordGranted q i (List.mem_range.mp item)
    have alignment : (savedBase small + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by
      change (root.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0
      have sp := q.stackAlign
      bv_omega
    simpa only [Access.permitted, Access.span, Crypto.RISCV64.Width.bytes, alignment, BEq.rfl, Bool.true_and]
      using wf
  exact replayResolved (entry_replay (rootCode q) pc even (restricted_scope scope root.mem) access) env tick m board state

end Crypto.Ed25519.Verify.RISCV64
