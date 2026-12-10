import Proofs.BlsG1InSubgroup.RISCVEntryFrame

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.AES128CTR.RISCV64 (DataGrants data_grants_append observations runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_public publicPath)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.RISCV64 (Image imagesAt codeBytes)
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

theorem scalar_launch_grants (again : Bool) (s : CPU) : DataGrants (scalarEntry again) s := by
  rw [scalarEntry,data_grants_append]
  refine ⟨?_, call_data _ _ _⟩
  rw [scalar_arguments_code]
  cases again <;> repeat' constructor

theorem scalar_launch_observations (again : Bool) {s t : CPU} (pc : s.pc = t.pc) :
    observations (scalarEntry again) s = observations (scalarEntry again) t := by
  have checked : sizedPhaseChecked 0 [] [] (scalarEntry again) = true := by cases again <;> decide +kernel
  have straight : publicPath (scalarEntry again) = true := by cases again <;> decide +kernel
  apply sized_phase_public checked straight pc
  intro r found
  change r ∈ ([] : List Crypto.RISCV64.Reg) at found
  contradiction

theorem retire_scalar_launch {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s actual : CPU} {machine : Machine} (again : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (scalarSetupOffset again)) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (agreement : BorrowAgreement scope.protected s actual)
    (permission : ScopedPermissions scope s.mem)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    ∃ final out, SailRun env tick machine actual (observations (scalarEntry again) s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (runDecoded (scalarEntry again) s) out ∧
      (∀ p, scope.protected p → out.mem.cells p = actual.mem.cells p) ∧
      ∀ e ∈ observations (scalarEntry again) s, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  obtain ⟨final,out,run,state,system,same,access⟩ :=
    retire_fragment (tick := tick) (scalar_entry_checked again) pc entry.image (wrapper_grants align entry)
      (scalar_launch_grants again s) agreement permission placed ram board view
  exact ⟨final,out,run,state,system,same,
    fun p held => (same.memory p held).symm.trans
      ((congrArg (·.cells p) (scalar_entry again base s pc).memory).trans (agreement.memory p held)),access⟩

theorem retire_field_launch {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s actual : CPU} {machine : Machine} (i : Fin 10)
    (pc : s.pc = base + (fieldSite i).offset) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (agreement : BorrowAgreement scope.protected s actual)
    (permission : ScopedPermissions scope s.mem)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    ∃ final out, SailRun env tick machine actual (observations (fieldLaunch i) s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (runDecoded (fieldLaunch i) s) out ∧
      (∀ p, scope.protected p → out.mem.cells p = actual.mem.cells p) ∧
      ∀ e ∈ observations (fieldLaunch i) s, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have atOffset : s.pc = base + BitVec.ofNat 64 (fieldSite i).offset.toNat := by simpa using pc
  obtain ⟨final,out,run,state,system,same,access⟩ :=
    retire_fragment (tick := tick) (field_launch_checked i) atOffset entry.image (wrapper_grants align entry)
      (field_launch_grants i s) agreement permission placed ram board view
  exact ⟨final,out,run,state,system,same,
    fun p held => (same.memory p held).symm.trans
      ((congrArg (·.cells p) (field_entry i base s pc).memory).trans (agreement.memory p held)),access⟩

theorem scalar_borrow_of_agreement {scope : BorrowScope} {s actual : CPU}
    (agreement : BorrowAgreement scope.protected s actual)
    (held : ∀ p, (Crypto.BlsG1Mul.Standard.RISCV64.scopeAt s).protected p → scope.protected p)
    (exclusive : ∀ p, (Crypto.BlsG1Mul.Standard.RISCV64.scopeAt s).exclusive p → scope.exclusive p)
    (image : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem)
    (placed : ∀ r : Image, ChunkCodePlacement ((imagesAt s).bytes r) ((imagesAt s).address r) s.mem)
    (ram : ∀ p, scope.protected p → RAMWindow p 1) :
    ScalarBorrow scope s actual := by
  have frame (r : Image) (j : Nat) (hj : j < byteLength ((imagesAt s).bytes r) + 2) :=
    agreement.memory ((imagesAt s).address r + BitVec.ofNat 64 j)
      (held _ (.inl (.inl (show codeBytes s _ from ⟨r,j,hj,rfl⟩))))
  refine ⟨agreement,held,exclusive,⟨?_,?_⟩,?_,ram⟩
  · intro r j hj
    have read := read8_of_cell _ (frame r j (by omega)).symm
    exact (congrArg UInt8.ofBitVec read).trans (image.bytes r j hj)
  · intro r j hj
    simpa only [Arm64.Memory.perm, frame r j (by omega)] using image.readOnly r j hj
  · intro r
    refine ⟨(placed r).window,?_,(placed r).packed⟩
    exact (canExec_cells_eq _ _ _ _ (frame r)).symm.trans (placed r).executable

#print axioms scalar_launch_observations
#print axioms retire_scalar_launch
#print axioms retire_field_launch
#print axioms scalar_borrow_of_agreement

end Crypto.BlsG1InSubgroup.RISCV64
