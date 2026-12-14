import Proofs.KzgChallenge.ARMCapacity

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.Challenge.ARM64.Qualified

open Arm64 (State)
open Crypto.ARM64.Imported (carry64_sub_ge runDecoded)
open Crypto.HMACSHA256.ARM64 (branch_step)

def passed (s : State) : State :=
  let size := s.mem.read64 (s.readReg64 .x2)
  let pre := (s.writeReg64 .x9 size).writeReg64 .x10 131240#64
  (pre.setPState (Arm64.AddWithCarry64 size (~~~131240#64) true).2).setPC (s.pc + 20#64)

theorem capacity_passed (s : State) (read : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (enough : 131240 ≤ (s.mem.read64 (s.readReg64 .x2)).toNat) :
    runDecoded checkOps s = passed s := by
  let pre := runDecoded (checkOps.take 3) s
  have split : runDecoded checkOps s =
      runDecoded [.addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0, .bCond .CC 156#64] pre := rfl
  have before := setup s read
  change pre = _ at before
  have a : pre.readReg64 .x9 = s.mem.read64 (s.readReg64 .x2) := by
    rw [before]
    simp (config := { decide := true }) [Arm64.Reg.x9, Arm64.Reg.x10]
  have b : pre.readReg64 .x10 = 131240#64 := by
    rw [before]
    simp (config := { decide := true }) [Arm64.Reg.x10]
  rw [split]
  simp only [runDecoded, compare, branch_step, Arm64.State.advancePC,
    Arm64.State.setPState, Arm64.State.setPC, a, b, carry64_sub_ge, passed]
  rw [before]
  simp [Arm64.State.setPC, enough, BitVec.add_assoc]

end Crypto.Kzg.Challenge.ARM64.Qualified
