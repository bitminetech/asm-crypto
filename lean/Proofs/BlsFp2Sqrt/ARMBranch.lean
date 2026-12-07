import Proofs.BlsFp2Sqrt.ARMDispatch
import Proofs.BlsFp2Sqrt.ARMCounter

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)

theorem compare_branch_state (s : State) (takenWhenNonzero : Bool) (r : Reg) (disp : Address) :
    execute (.cbz .W64 takenWhenNonzero r disp) s =
      if (s.readReg64 r != 0#64) = takenWhenNonzero then s.setPC (s.pc + disp) else s.advancePC := by
  cases takenWhenNonzero <;> by_cases zero : s.readReg64 r = 0#64 <;>
    simp [execute, execInstWithSvc, State.readReg, State.readReg64, zero] <;> rfl

theorem compare_branch_pure (takenWhenNonzero : Bool) (r : Reg) (disp : Address) :
    PureOperation (.cbz .W64 takenWhenNonzero r disp) where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rw [compare_branch_state]; split <;> rfl
  projects := by
    intro s
    rw [compare_branch_state, compare_branch_state, projection_read64]
    split <;> cases s <;> rfl
  keepsPlatform := by intro s; rw [compare_branch_state]; split <;> cases s <;> rfl

set_option maxHeartbeats 2500000 in
theorem branch_at {base : Address} {s : State} {off : Nat}
    (takenWhenNonzero : Bool) (reg : Reg) (disp : Address)
    (pc : s.pc = base + BitVec.ofNat 64 off) (small : off < 2^64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (site : decodeAt wrapperImage off = some (.cbz .W64 takenWhenNonzero reg disp)) :
    let op : Instr := .cbz .W64 takenWhenNonzero reg disp
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  let op : Instr := .cbz .W64 takenWhenNonzero reg disp
  have code : (imageAt base .wrapper).fetch s.pc = some op := by
    have off' : (s.pc - base).toNat = off := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [off']
    exact site
  have active : (execute op s).status = .Running := by
    change (execute (.cbz .W64 takenWhenNonzero reg disp) s).status = .Running
    rw [compare_branch_state]
    split <;> exact live
  exact .step (routine := .wrapper) (.pure (compare_branch_pure takenWhenNonzero reg disp))
    live code (loaded_fetch_of_fetch loaded code) (.nil _ active)

end Crypto.BlsFp2Sqrt.ARM64
