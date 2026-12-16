import Proofs.KzgComputeChallenge.RISCVValidateStage

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

open Crypto.RISCV64.SailPort
variable {c : Invocation rom base s size} {d : Invocation rom base t size}


open Crypto.RISCV64 (reg_advance pc_advance)

def pointChecked (s : CPU) := pointBranch.step s

theorem check_point (site : u.pc = base + 84#64)
    : (pointChecked u).pc = base + (if u.reg 10#5 = 0 then 86#64 else 212#64) ∧
      (pointChecked u).mem = u.mem ∧ (∀ r, (pointChecked u).reg r = u.reg r) := by
  rw [pointChecked,point_effect]
  split <;> simp only [Crypto.RISCV64.CPU.advance,site,BitVec.add_assoc] <;> exact ⟨rfl,trivial,fun _ => rfl⟩

theorem resume_validator {env : Environment rom base s size} {load : ValidationLoad c}
    {events : List Crypto.KzgValidateG1.RISCV64.Event} {m last : Machine} (a : Validating c u)
    (run : ValidateRun (m := m) load a.call a.args env tick events last v) :
    v.reg 10#5 = Crypto.KzgValidateG1.status (commitment s) ∧
    Resume s s v ∧ v.pc = base + 84#64 ∧
    (v.reg 10#5 = 0 ∨ v.reg 10#5 = 5) ∧
    v.reg 9#5 = u.reg 9#5 ∧
    v.reg 18#5 = u.reg 18#5 ∧
    v.reg 20#5 = u.reg 20#5 ∧
    v.reg 21#5 = u.reg 21#5 := by
  have result := run.path.value
  have status := result.status.trans (congrArg Crypto.KzgValidateG1.status a.bytes)
  refine ⟨status,a.anchor.after ⟨result.stack.trans a.args.stack,result.gp,result.tp⟩,
    result.pc.trans a.link,?_,result.saved ⟨2,9#5⟩ (by decide),result.saved ⟨3,18#5⟩ (by decide),
    result.saved ⟨5,20#5⟩ (by decide),result.saved ⟨6,21#5⟩ (by decide)⟩
  rw [status,Crypto.KzgValidateG1.status]
  split <;> simp

#print axioms resume_validator
end Crypto.Kzg.ComputeChallenge.RISCV64
