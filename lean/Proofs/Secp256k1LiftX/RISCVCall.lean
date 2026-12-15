import Proofs.Secp256k1LiftX.RISCVPrepare
import Proofs.X86_64.Memory64

namespace Crypto.Secp256k1.LiftX.RISCV64

set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

open LiftXImage.RISCV64 (mulTarget addTarget subTarget powTarget)

def targetOffset (i : CallIndex) : Nat :=
  match (plan i).op with
  | .field .mul => mulTarget
  | .field .add => addTarget
  | .field .sub => subTarget
  | .power => powTarget

open Crypto.RISCV64 (CPU Addr Reg reg_put)
open Crypto.Poly1305.RISCV64 (Op execute)

def branchOffset (i : CallIndex) : Nat := argumentOffset i + ((callArguments i).map Op.width).sum
def linkOffset (i : CallIndex) : Nat := branchOffset i + 4
def displacement (i : CallIndex) : Addr := BitVec.ofNat 64 (targetOffset i - branchOffset i)
def callInstruction (i : CallIndex) : Op := .core (.core (.jal 1 (displacement i)))

theorem branch_link : ∀ i : CallIndex, atOffset (branchOffset i) = some (callInstruction i) := by decide +kernel

private theorem call_advance : ∀ i : CallIndex,
    BitVec.ofNat 64 (branchOffset i) + displacement i = BitVec.ofNat 64 (targetOffset i) := by decide +kernel

def entered (i : CallIndex) (s : CPU) : CPU := (callInstruction i).step (execute (callArguments i) s)

structure EnteredCall (i : CallIndex) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (targetOffset i)
  link : t.reg 1 = base + BitVec.ofNat 64 (linkOffset i)
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  target : t.reg 13 = slotAddress s (plan i).result
  left : t.reg 10 = slotAddress s (plan i).left
  right : t.reg 11 = argumentValue s (plan i).right
  constants : t.reg 12 = s.reg 27
  output : t.reg 9 = s.reg 9
  input : t.reg 18 = s.reg 18
  tag : t.reg 19 = s.reg 19
  pool : t.reg 27 = s.reg 27


theorem enter_call_effect (i : CallIndex) (base : Addr) (s : CPU) (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    EnteredCall i base s (entered i s) := by
  let prepared := execute (callArguments i) s
  have prep := prepare_arguments i s
  have position : prepared.pc = base + BitVec.ofNat 64 (branchOffset i) := by
    rw [show prepared.pc = _ from prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  change EnteredCall i base s ((callInstruction i).step prepared)
  constructor
  · change prepared.pc + displacement i = _
    rw [position, BitVec.add_assoc, call_advance]
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 1 = _
    rw [show (prepared.put 1 (prepared.pc + 4#64)).reg 1 = prepared.pc + 4#64 by simp,
      position, BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    rfl
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 2 = _
    simpa (config := {decide := true}) only [reg_put] using prep.stack
  · exact prep.memory
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 13 = _
    simpa (config := {decide := true}) only [reg_put] using prep.result
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 10 = _
    simpa (config := {decide := true}) only [reg_put] using prep.left
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 11 = _
    simpa (config := {decide := true}) only [reg_put] using prep.right
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 12 = _
    simpa (config := {decide := true}) only [reg_put] using prep.constants

  · change (prepared.put 1 (prepared.pc + 4#64)).reg 9 = _
    simpa (config := {decide := true}) only [reg_put] using prep.output
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 18 = _
    simpa (config := {decide := true}) only [reg_put] using prep.input
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 19 = _
    simpa (config := {decide := true}) only [reg_put] using prep.tag
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 27 = _
    simpa (config := {decide := true}) only [reg_put] using prep.pool

end Crypto.Secp256k1.LiftX.RISCV64
