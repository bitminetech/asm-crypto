import Proofs.BlsFp2Sqrt.RISCVCompareLoop

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access reg_put reg_advance memory_put memory_advance pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (scalar)

def comparisonPacket : List Op := compareBody ++ [compareBranch]

structure CompareGrants (s : CPU) : Prop where
  left : (Access.read (s.reg 11#5) .double).permitted s.mem = true
  right : (Access.read (s.reg 12#5) .double).permitted s.mem = true

private theorem packet_grants (s : CPU) (allowed : CompareGrants s) : DataGrants comparisonPacket s := by
  have permittedLeft : (Access.read (s.reg 11#5 + 0#64) .double).permitted s.mem = true := by
    rw [BitVec.add_zero]
    exact allowed.left
  have permittedRight : (Access.read (((loadDouble 14 11).step s).reg 12#5 + 0#64) .double).permitted
      ((loadDouble 14 11).step s).mem = true := by
    rw [load_effect, reg_put, reg_advance, memory_put, memory_advance, BitVec.add_zero]
    exact allowed.right
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · change ((Access.read _ .double).permitted s.mem && true) = true
    rw [Bool.and_true]
    exact permittedLeft
  · change ((Access.read _ .double).permitted ((loadDouble 14 11).step s).mem && true) = true
    rw [Bool.and_true]
    exact permittedRight

def compareEvents (pc left right : Addr) : List (List Access) :=
  [[.fetch pc 2, .read left .double], [.fetch (pc + 2#64) 2, .read right .double],
   [.fetch (pc + 4#64) 2], [.fetch (pc + 6#64) 2], [.fetch (pc + 8#64) 2],
   [.fetch (pc + 10#64) 2], [.fetch (pc + 12#64) 2], [.fetch (pc + 14#64) 2]]

set_option maxRecDepth 12000 in
theorem comparison_observes (s : CPU) :
    observations comparisonPacket s = compareEvents s.pc (s.reg 11#5) (s.reg 12#5) := by
  unfold comparisonPacket
  rw [observations_append]
  have body := compare_body_effect s
  have last : observations [compareBranch] (Crypto.AES128CTR.RISCV64.runDecoded compareBody s) =
      [[.fetch (s.pc + 14#64) 2]] := by
    change [[Access.fetch (Crypto.AES128CTR.RISCV64.runDecoded compareBody s).pc 2]] = _
    rw [body.pc]
  rw [last]
  simp (config := {decide := true}) only [compareBody, observations, load_effect, xor_effect, or_effect, step_addi,
    load_accesses, xor_accesses, or_accesses, addi_accesses, reg_put, reg_advance, pc_put, pc_advance,
    if_pos, if_neg, BitVec.add_zero, BitVec.add_assoc]
  rfl

theorem comparison_step {base : Addr} (c : Invocation base) {s : CPU}
    (mapped : Mapped base s) (allowed : CompareGrants s) (offset : Nat)
    (site : offset = 102 ∨ offset = 234)
    (pc : s.pc = base + BitVec.ofNat 64 offset) :
    Replay riscvInstructions base s (compareEvents s.pc (s.reg 11#5) (s.reg 12#5)) (compareIteration s) := by
  have checked : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment riscvInstructions offset comparisonPacket = true := by
    rcases site with rfl | rfl
    · exact compare_image.1
    · exact compare_image.2
  have retired := fragment_replay checked pc (mapped.encoded .wrapper) (mapped.grants c .wrapper) (packet_grants s allowed)
  rw [comparison_observes] at retired
  change Replay riscvInstructions base s _
    (Crypto.AES128CTR.RISCV64.runDecoded (compareBody ++ [compareBranch]) s) at retired
  rw [Crypto.AES128CTR.RISCV64.run_append] at retired
  exact retired

end Crypto.BlsFp2Sqrt.RISCV64
