import Proofs.BlsMillerDouble.ARMCode
import Proofs.BlsMillerDouble.Segments
import Proofs.BlsG2Double.ARMZero

set_option autoImplicit false
namespace Crypto.BlsMillerDouble.ARM64

open Arm64 (State)
open Crypto.BlsG2Double.ARM64 (zeroTest ZeroReads zero_effect)
open Crypto.BlsMiller (Layout Inputs)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ChaCha20.ARM64 (execute)

def tested (cpu : State) := runDecoded zeroTest cpu

theorem test_value (cpu : State) (reads : ZeroReads cpu) {l : Layout} (p : Pointers l cpu)
    {m : Arm64.Memory} (h : Inputs l m)
    (z : readFp2 cpu.mem (l.t + 192#64) = readFp2 m (l.t + 192#64)) :
    (tested cpu).pstate.z = infinity l m := by
  have flag := (zero_effect cpu reads).zero
  rw [p.point, z] at flag
  rw [show (tested cpu).pstate.z = _ from flag, infinity, h.infinity]
  exact (BlsG2Double.zero_components _ _).symm

theorem skip_effect (cpu : State) :
    (execute skip cpu).pc = (if cpu.pstate.z then cpu.pc + 288#64 else cpu.pc + 4#64) ∧
    (execute skip cpu).mem = cpu.mem ∧ (execute skip cpu).regs = cpu.regs ∧
    (execute skip cpu).sp = cpu.sp ∧ (execute skip cpu).status = cpu.status := by
  cases flag : cpu.pstate.z <;>
    simp [skip, execute, Arm64.execInstWithSvc, Arm64.ConditionHolds, flag,
      State.setPC, State.advancePC]

theorem route (cpu : State) (reads : ZeroReads cpu) {l : Layout} (p : Pointers l cpu)
    {m : Arm64.Memory} (h : Inputs l m)
    (z : readFp2 cpu.mem (l.t + 192#64) = readFp2 m (l.t + 192#64))
    {base : BitVec 64} (pc : cpu.pc = base + 272#64) :
    let t := execute skip (tested cpu)
    t.pc = base + (if infinity l m then 644#64 else 360#64) ∧ t.mem = cpu.mem := by
  have facts := zero_effect cpu reads
  refine ⟨?_, (skip_effect _).2.1.trans facts.memory⟩
  rw [(skip_effect _).1, test_value cpu reads p h z, show (tested cpu).pc = _ from facts.pc, pc]
  cases infinity l m <;> simp [BitVec.add_assoc]

#print axioms test_value
#print axioms skip_effect
#print axioms route

end Crypto.BlsMillerDouble.ARM64
