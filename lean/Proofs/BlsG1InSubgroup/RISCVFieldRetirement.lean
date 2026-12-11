import Proofs.BlsG1InSubgroup.RISCVFieldArguments
import Proofs.BlsFpMul.RISCVStandardAmbient
import Proofs.BlsFpAdd.RISCVStandardAmbient
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff canExec_cells_eq caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (writeWords)

set_option maxRecDepth 22000
set_option maxHeartbeats 14000000

structure FieldPublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  link : s.reg 1#5 = t.reg 1#5
  stack : s.reg 2#5 = t.reg 2#5
  left : s.reg 10#5 = t.reg 10#5
  right : s.reg 11#5 = t.reg 11#5
  output : s.reg 12#5 = t.reg 12#5

theorem field_entry_public {i : Fin 10} {base : Addr} {s t u v : CPU}
    (a : FieldEntry i base s u) (b : FieldEntry i base t v)
    (stack : s.reg 2#5 = t.reg 2#5) (point : s.reg 9#5 = t.reg 9#5) :
    FieldPublic u v := by
  obtain ⟨left,right,output⟩ := field_addresses_public i base stack point
  exact ⟨a.pc.trans b.pc.symm, a.link.trans b.link.symm, a.stack.trans (stack.trans b.stack.symm),
    a.left.trans (left.trans b.left.symm), a.right.trans (right.trans b.right.symm),
    a.output.trans (output.trans b.output.symm)⟩

#print axioms field_entry_public

namespace Product

open Crypto.Poly1305.RISCV64 (Op CodeGrants Replay ScheduledExecution execute fragment_replay loaded observations)
open Crypto.BlsFpMul.RISCV64.StandardCall
  (Call CallResult call_result_from_agreement call_grants image_checked operand_forms
    sail_certificate stagedCode scope public_trace initialRegisters
    serial_effect SerialResult resultRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion save_outside)
open Crypto.BlsFpMul.RISCV64 (writeLimbs)

private abbrev image := Crypto.BlsFpMul.Standard.riscvInstructions

private theorem native_path {base : Addr} (c : Call base) :
    ∃ events, Replay image base c.cpu stagedCode events (execute stagedCode c.cpu) := by
  have runnable : c.cpu.mem.canExec base (byteLength image) = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j found
    exact (allPerm_true_iff _ _ _ _).mp c.executable j (by
      change j < byteLength image + 2
      omega)
  have entry : CodeGrants image base c.cpu := ⟨c.codeAlign, runnable⟩
  exact fragment_replay image_checked (by simpa using c.pc) c.code entry (call_grants c.cpu c.data)

theorem retire {base : Addr} {parent : BorrowScope} {env : MemorySchedule parent.protected}
    {tick : Nat} {actual : CPU} {machine : Machine}
    (call : Call base)
    (owned : ∀ e ∈ observations stagedCode call.cpu, ∀ a ∈ e, CallAccess parent (memoryEvent a))
    (agreement : BorrowAgreement parent.protected call.cpu actual)
    (held : ∀ p, (scope base call.cpu).protected p → parent.protected p)
    (code : loaded image base actual) (placed : ChunkCodePlacement image base actual.mem)
    (codeHeld : ∀ i < byteLength image + 2, parent.protected (base + BitVec.ofNat 64 i))
    (ram : ∀ p, parent.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ events final out, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧ CallResult call out ∧
      BorrowAgreement parent.protected (execute stagedCode call.cpu) out ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess parent (memoryEvent a)) ∧
      events.length = stagedCode.length ∧ events = observations stagedCode call.cpu ∧
      (∀ addr, parent.protected addr → ¬(stackRegion call.cpu).Contains addr →
        ¬(resultRegion call.cpu).Contains addr → out.mem.cells addr = call.cpu.mem.cells addr) := by
  obtain ⟨events,path⟩ := native_path call
  have rights := path.observations_eq.symm ▸ owned
  obtain ⟨out,run,agree⟩ := path.scheduled env tick agreement
    (fun e he a ha => within_scope (rights e he a ha)) (fun j hj => codeHeld j (by omega))
  have exec (n : Nat) (s : CPU) (before : s.mem.canExec base (byteLength image + 2) = true) :
      (env.advance n s).canExec base (byteLength image + 2) = true :=
    (canExec_cells_eq _ _ _ _ (fun j hj => env.preserves n s _ (codeHeld j hj))).symm.trans before
  have placement := ScheduledExecution.placement run code placed (fun j hj => codeHeld j (by omega)) exec (by
    intro e he a ha kind
    exact data_window_of_scope (rights e he a ha) ram kind)
  obtain ⟨final,retired,view,stable⟩ := run.to_sail placement operand_forms
    (fun m i profile inside => sail_certificate m i profile inside) board state
  have narrowed : BorrowAgreement (scope base call.cpu).protected (execute stagedCode call.cpu) out :=
    ⟨agree.pc, agree.registers, fun p h => agree.memory p (held p h)⟩
  refine ⟨events,final,out,retired,view,stable,call_result_from_agreement call path narrowed,agree,rights,path.event_count,path.observations_eq,?_⟩
  intro addr held outsideStack outsideResult
  obtain ⟨answer, serial⟩ := serial_effect call.cpu call.inputs
  have effect : SerialResult call.cpu (execute stagedCode call.cpu) answer := serial
  refine (agree.memory addr held).symm.trans ?_
  rw [effect.memory, writeLimbs]
  refine (writeWords_outside _ _ _ _ _
    (caller_outside_delta _ call.regions.result addr outsideResult)).trans ?_
  exact save_outside call.cpu call.regions.stack addr outsideStack

theorem observations_public {s t : CPU} (same : FieldPublic s t) :
    observations stagedCode s = observations stagedCode t := by
  apply public_trace
  refine ⟨same.pc,?_⟩
  intro r h
  simp only [initialRegisters,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Crypto.RISCV64.reg_zero,Crypto.RISCV64.reg_zero]
  · exact same.link
  · exact same.stack
  · exact same.left
  · exact same.right
  · exact same.output

#print axioms observations_public
#print axioms retire

end Product

namespace Sum

open Crypto.BlsFpAdd.RISCV64.Standard (Call Result scopeAt native_path sail_image fullCode
  entryConstantAddr entry_serial result_from_agreement preserves_registers entry_public)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun Loaded)

private abbrev image := Crypto.BlsFpAdd.StandardImage.riscvInstructions

theorem retire {base : Addr} {parent : BorrowScope} {env : MemorySchedule parent.protected}
    {tick : Nat} {actual : CPU} {machine : Machine}
    (call : Call base)
    (rights : ∀ e ∈ observations fullCode call.cpu, ∀ a ∈ e, CallAccess parent (memoryEvent a))
    (agreement : BorrowAgreement parent.protected call.cpu actual)
    (held : ∀ p, (scopeAt base call.cpu).protected p → parent.protected p)
    (code : ScheduledCode env image base actual)
    (ram : ∀ p, parent.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    ∃ final out, SailRun env tick machine actual (observations fullCode call.cpu) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧ Result call out ∧
      BorrowAgreement parent.protected (Crypto.P256.ModAdd.RISCV64.execute fullCode call.cpu) out ∧
      (∀ e ∈ observations fullCode call.cpu, ∀ a ∈ e, CallAccess parent (memoryEvent a)) ∧
      (∀ addr, parent.protected addr → ¬(Region.mk (call.cpu.reg 12#5) 48).Contains addr →
        out.mem.cells addr = call.cpu.mem.cells addr) := by
  have path := native_path call
  obtain ⟨out, run, agree⟩ := path.scheduled env tick agreement
    (fun e he a ha => within_scope (rights e he a ha)) code.held
  obtain ⟨final, retired, view, stable⟩ := run.to_sail sail_image code ram rights board state
  have constants : readLimbs call.cpu.mem (entryConstantAddr call.cpu.pc) = Crypto.BlsFpNeg.modulusWords := by
    rw [call.pc]
    exact call.constantsMatch
  obtain ⟨memory, ret, _, status⟩ := entry_serial call.cpu constants call.leftBound call.rightBound
  have narrowed : BorrowAgreement (scopeAt base call.cpu).protected
      (Crypto.P256.ModAdd.RISCV64.execute fullCode call.cpu) out :=
    ⟨agree.pc, agree.registers, fun p h => agree.memory p (held p h)⟩
  refine ⟨final,out,retired,view,stable,
    result_from_agreement call narrowed memory status ret (preserves_registers call.cpu),agree,rights,?_⟩
  intro addr held outside
  refine (agree.memory addr held).symm.trans ?_
  rw [show (Crypto.P256.ModAdd.RISCV64.execute fullCode call.cpu).mem = _ from memory]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ call.resultValid addr outside)

theorem observations_public {s t : CPU} (same : FieldPublic s t) :
    observations fullCode s = observations fullCode t :=
  entry_public ⟨same.pc,same.left,same.right,same.output,same.link,same.stack⟩

#print axioms observations_public
#print axioms retire

end Sum

end Crypto.BlsG1InSubgroup.RISCV64
