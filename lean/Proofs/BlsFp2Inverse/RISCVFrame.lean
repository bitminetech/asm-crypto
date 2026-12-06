import Proofs.BlsFp2Inverse.RISCVWindows
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access reg_put reg_advance reg_write reg_zero)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants data_grants_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.HMACSHA256 (stackRegion_slice)

def allocation : List Op := enter.take 1
def spills : List Op := enter.drop 1
def restores : List Op := leave.take 4
def finish : List Op := leave.drop 4

theorem enter_partition : enter = allocation ++ spills := by decide +kernel
theorem leave_partition : leave = restores ++ finish := by decide +kernel

theorem wrapper_windows :
    sizedPhaseChecked 128 [] [] allocation = true ∧
      sizedPhaseChecked 128 [] [2] spills = true ∧
      sizedPhaseChecked 128 [2] [] restores = true ∧
      sizedPhaseChecked 128 [] [] finish = true := by decide +kernel

private theorem pure_grants {ops : List Op} {s : CPU}
    (checked : sizedPhaseChecked 128 [] [] ops = true) : DataGrants ops s :=
  sized_phase_grants ⟨by simp, by simp⟩ checked

private theorem working_frame (s : CPU) : (layout s).temporary = (frame s).base + 1120#64 := by
  change s.reg 2 - 128#64 = s.reg 2 - 1248#64 + 1120#64
  bv_omega

theorem allocation_effect (s : CPU) :
    (runDecoded allocation s).reg 2 = (layout s).temporary ∧ (runDecoded allocation s).mem = s.mem := by
  change ((s.advance 2).put 2 (s.reg 2 + (-128#64))).reg 2 = s.reg 2 - 128#64 ∧
    ((s.advance 2).put 2 (s.reg 2 + (-128#64))).mem = s.mem
  simp [reg_put, BitVec.sub_eq_add_neg]

theorem enter_grants {base : Addr} (c : Invocation base) : DataGrants enter c.cpu := by
  rw [enter_partition, data_grants_append]
  refine ⟨pure_grants wrapper_windows.1, ?_⟩
  have allocate := allocation_effect c.cpu
  apply sized_phase_grants (s := runDecoded allocation c.cpu) ?_ wrapper_windows.2.1
  refine ⟨by simp, ?_⟩
  intro r member off aligned fits
  have isSP : r = 2 := by simpa using member
  subst r
  rw [allocate.1, allocate.2, working_frame, BitVec.add_assoc,
    ← show BitVec.ofNat 64 1120 = 1120#64 from rfl, ← BitVec.ofNat_add]
  exact stack_write c _ (by omega) (by change 1120 + off + 8 ≤ 1248; omega)

theorem leave_grants {base : Addr} (c : Invocation base) {s : CPU}
    (stack : s.reg 2 = (layout c.cpu).temporary)
    (same : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) : DataGrants leave s := by
  rw [leave_partition, data_grants_append]
  refine ⟨sized_phase_grants ?_ wrapper_windows.2.2.1, pure_grants wrapper_windows.2.2.2⟩
  refine ⟨?_, by simp⟩
  intro r member off aligned fits
  have isSP : r = 2 := by simpa using member
  subst r
  rw [stack, working_frame, BitVec.add_assoc,
    ← show BitVec.ofNat 64 1120 = 1120#64 from rfl, ← BitVec.ofNat_add]
  apply same
  exact stack_read c _ (by omega) (by change 1120 + off + 8 ≤ 1248; omega)

theorem enter_path {base : Addr} (c : Invocation base) :
    Replay riscvInstructions base c.cpu (observations enter c.cpu) (runDecoded enter c.cpu) :=
  fragment_replay enter_checked (by simpa using c.pc) (c.encoded .wrapper)
    ((Mapped.initial c).grants c .wrapper) (enter_grants c)

theorem leave_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + 86#64) (mapping : Mapped base s) (stack : s.reg 2 = (layout c.cpu).temporary)
    (same : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) :
    Replay riscvInstructions base s (observations leave s) (runDecoded leave s) :=
  fragment_replay leave_checked pc (mapping.encoded .wrapper) (mapping.grants c .wrapper)
    (leave_grants c stack same)

end Crypto.BlsFp2Inverse.RISCV64
