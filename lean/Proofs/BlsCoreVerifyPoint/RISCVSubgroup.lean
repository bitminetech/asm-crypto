import Proofs.BlsCoreVerifyPoint.RISCVBranches

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)


def subgroupFlag := insn (.load .double 5 2 0) 2
def subgroupGuard := insn (.branch .eq 5 0 154) 4

theorem subgroup_branch {base : Addr} {s : CPU} (pc : s.pc = base + 64#64) :
    let flag := s.mem.read64 (s.reg 2#5)
    let u := execute [subgroupFlag, subgroupGuard] s
    u.pc = base + (if flag = 0#64 then 220#64 else 70#64) ∧
      u.reg 2#5 = s.reg 2#5 ∧ (∀ r : BitVec 5, r ≠ 5#5 → u.reg r = s.reg r) ∧ u.mem = s.mem := by
  simp (config := {decide := true}) [subgroupFlag, subgroupGuard, insn, Crypto.Poly1305.RISCV64.scalar, execute, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.CPU.advance, pc]
  all_goals split <;> simp_all [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, BitVec.add_assoc]
  all_goals
    intro r hr
    have hn : 5 ≠ r.toNat := fun e => hr (BitVec.eq_of_toNat_eq e.symm)
    simp [Vector.getElem_set_ne, hn]

theorem flag_data (s : CPU)
    (read : (Access.read (s.reg 2#5 + 0#64) .double).permitted s.mem = true) :
    DataGrants [subgroupFlag, subgroupGuard] s := by
  refine ⟨?_, rfl, True.intro⟩
  change (((Access.read (s.reg 2#5 + 0#64) .double).permitted s.mem) && true) = true
  simp only [read, Bool.and_self]

theorem subgroup_checked : checkFragment 64 [subgroupFlag,subgroupGuard] = true := by
  decide +kernel

theorem predicate_path {base : Addr} (s : CPU)
    (pc : s.pc = base + 64#64) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s)
    (read : (Access.read (s.reg 2#5) .double).permitted s.mem = true) :
    Replay base s [[Access.fetch s.pc 2, Access.read (s.reg 2#5 + 0#64) .double],
      [Access.fetch (s.pc + 2#64) 4]] (execute [subgroupFlag,subgroupGuard] s) := by
  have path := fragment_replay subgroup_checked pc image entry (flag_data s (by simpa using read))
  have trace : observations [subgroupFlag,subgroupGuard] s =
      [[Access.fetch s.pc 2, Access.read (s.reg 2#5 + 0#64) .double],[Access.fetch (s.pc + 2#64) 4]] := by
    rfl
  rw [trace] at path
  exact path

#print axioms subgroup_branch
#print axioms flag_data
#print axioms subgroup_checked
#print axioms predicate_path

end Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper
