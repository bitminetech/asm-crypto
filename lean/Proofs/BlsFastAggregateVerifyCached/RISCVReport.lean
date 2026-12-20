import Proofs.BlsFastAggregateVerifyCached.RISCVRelease
import Proofs.BlsFastAggregateVerifyCached.RISCVHeaderReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFastAggregateVerifyCached.Image
def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op len)

def statusOp (r : Bool) : Op := insn (.addi 10 0 (BitVec.ofNat 64 r.toNat)) 2

theorem status_effect (r : Bool) (s : CPU) :
    (statusOp r).step s = (s.advance 2).put 10#5 (BitVec.ofNat 64 r.toNat) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [statusOp, insn, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]

def reportOffset (r : Bool) : Nat := if r then 460 else 428

def nextOffset (r : Bool) : Nat := if r then 462 else 430

theorem status_checked (r : Bool) :
    checkFragment (reportOffset r) [statusOp r] = true := by
  cases r <;> decide +kernel

def report (r : Bool) (s : CPU) := (s.advance 2).put 10#5 (BitVec.ofNat 64 r.toNat)
def reportEvents (r : Bool) (base : Addr) := [[Access.fetch (base + BitVec.ofNat 64 (reportOffset r)) 2]]

theorem report_pc {base : Addr} {s : CPU} {r : Bool}
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r)) :
    (report r s).pc = base + BitVec.ofNat 64 (nextOffset r) := by
  change s.pc + 2#64 = _
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  cases r <;> rfl

theorem report_replay {base : Addr} (r : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (reportOffset r))
    (image : CodeLoadedAt base s) (code : CodeGrants riscvInstructions base s) :
    Replay base s (reportEvents r base) (report r s) := by
  have data : DataGrants [statusOp r] s := by apply DataGrants.no_memory; cases r <;> decide +kernel
  have run := fragment_replay (status_checked r) pc image code data
  have trace : observations [statusOp r] s = [[Access.fetch s.pc 2]] := rfl
  rw [trace,pc] at run
  unfold report
  rw [← status_effect]
  exact run


def back := insn (.jump (-32)) 2

theorem jump_checked : checkFragment 462 [back] = true := by decide +kernel

theorem short_replay {base : Addr} (s : CPU)
    (pc : s.pc = base + 462#64)
    (image : CodeLoadedAt base s) (code : CodeGrants riscvInstructions base s) :
    Replay base s [[Access.fetch (base+462#64) 2]] {s with pc := base+430#64} := by
  have data : DataGrants [back] s := by apply DataGrants.no_memory; decide +kernel
  have run := fragment_replay jump_checked pc image code data
  have trace : observations [back] s = [[Access.fetch s.pc 2]] := rfl
  have step : back.step s = {s with pc := base+430#64} := by
    change {s with pc := s.pc + (-32#64)} = _
    rw [pc,BitVec.add_assoc]
    rfl
  rw [trace,pc] at run
  rw [← step]
  exact run

#print axioms status_effect
#print axioms status_checked
#print axioms report_pc
#print axioms report_replay
#print axioms jump_checked
#print axioms short_replay

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
