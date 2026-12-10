import Proofs.BlsG1InSubgroup.RISCVScalarPair

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions riscvMulPointDelta)
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

set_option maxRecDepth 16000
set_option maxHeartbeats 13000000

def scalarSetupOffset (again : Bool) : Nat := if again then 76 else 60
def scalarCallOffset (again : Bool) : Nat := if again then 88 else 72

def scalarEntry (again : Bool) : List Op :=
  scalarArguments again ++ [linkedCall riscvMulPointDelta (scalarCallOffset again)]

theorem scalar_entry_checked (again : Bool) :
    checkFragment riscvInstructions (scalarSetupOffset again) (scalarEntry again) = true := by
  cases again <;> decide +kernel

structure ScalarEntry (again : Bool) (base : Addr) (s out : CPU) : Prop where
  point : out.reg 10 = if again then s.reg 2 + 144#64 else s.reg 9
  scalar : out.reg 11 = base + BitVec.ofInt 64 Crypto.BlsG1InSubgroup.Image.riscvScalarDelta
  output : out.reg 12 = if again then s.reg 2 else s.reg 2 + 144#64
  stack : out.reg 2 = s.reg 2
  memory : out.mem = s.mem
  pc : out.pc = base + BitVec.ofInt 64 riscvMulPointDelta
  link : out.reg 1 = base + BitVec.ofNat 64 (scalarCallOffset again + 4)

theorem scalar_entry (again : Bool) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (scalarSetupOffset again)) :
    ScalarEntry again base s (runDecoded (scalarEntry again) s) := by
  have start : s.pc = base + scalarArgOffset again := by
    cases again <;> simpa only [scalarArgOffset,scalarSetupOffset,if_true,Bool.false_eq_true,if_false] using pc
  have setup := scalar_arguments again base s start
  have ready : (runDecoded (scalarArguments again) s).pc =
      base + BitVec.ofNat 64 (scalarCallOffset again) := by
    cases again <;> simpa only [scalarCallOffset,if_true,Bool.false_eq_true,if_false] using setup.pc
  obtain ⟨target, link, sp, p, sc, dst, mem⟩ :=
    call_effect (runDecoded (scalarArguments again) s) base riscvMulPointDelta (scalarCallOffset again) ready
  rw [scalarEntry, run_append]
  exact ⟨p.trans setup.point,sc.trans setup.scalar,dst.trans setup.output,
    sp.trans setup.stack,mem.trans setup.memory,target,link⟩

theorem scalar_same_public (again : Bool) (base : Addr) (s t : CPU)
    (sPC : s.pc = base + BitVec.ofNat 64 (scalarSetupOffset again))
    (tPC : t.pc = base + BitVec.ofNat 64 (scalarSetupOffset again))
    (stack : s.reg 2 = t.reg 2) (source : s.reg 9 = t.reg 9) :
    ScalarPublic (runDecoded (scalarEntry again) s) (runDecoded (scalarEntry again) t) := by
  have a := scalar_entry again base s sPC
  have b := scalar_entry again base t tPC
  refine ⟨a.pc.trans b.pc.symm, a.stack.trans (stack.trans b.stack.symm),?_,a.scalar.trans b.scalar.symm,?_⟩
  · have same : (if again then s.reg 2 else s.reg 2 + 144#64) =
        (if again then t.reg 2 else t.reg 2 + 144#64) := by rw [stack]
    exact a.output.trans (same.trans b.output.symm)
  · have same : (if again then s.reg 2 + 144#64 else s.reg 9) =
        (if again then t.reg 2 + 144#64 else t.reg 9) := by rw [stack,source]
    exact a.point.trans (same.trans b.point.symm)

#print axioms scalar_entry_checked
#print axioms scalar_entry
#print axioms scalar_same_public

end Crypto.BlsG1InSubgroup.RISCV64
