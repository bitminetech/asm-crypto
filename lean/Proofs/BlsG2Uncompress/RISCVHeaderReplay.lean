import Proofs.BlsG2Uncompress.RISCVScanReplay

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def HeaderTest.offset : HeaderTest → Nat
  | .compressed => 0x24
  | .infinity => 0x2c
  | .infinityHeader => 0x34

set_option maxRecDepth 20000 in
theorem header_branch_checked (test : HeaderTest) : checkFragment test.offset test.code = true := by
  cases test with
  | compressed => exact compressed_checked
  | infinity => exact infinity_checked
  | infinityHeader => exact infinity_header_checked

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem header_data (test : HeaderTest) (s : CPU) : DataGrants test.code s := by
  apply DataGrants.no_memory
  cases test <;> decide +kernel

theorem header_linked {base : Addr} (test : HeaderTest) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 test.offset) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s) :
    Replay base s (observations test.code s) (execute test.code s) :=
  fragment_replay (header_branch_checked test) pc image entry (header_data test s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem header_observations (test : HeaderTest) (s t : CPU) (pc : s.pc = t.pc) :
    observations test.code s = observations test.code t := by
  cases test <;> simp (config := {decide := true}) [HeaderTest.code, testCompressed, testInfinity,
    testInfinityHeader, observations, insn, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, scalar,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, CPU.advance, CPU.put, pc]


theorem header_paired {base : Addr} (test : HeaderTest) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 test.offset)
    (pcT : t.pc = base + BitVec.ofNat 64 test.offset)
    (header : s.reg 19#5 = t.reg 19#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute test.code s) ∧
      Replay base t events (execute test.code t) ∧
      (execute test.code s).pc = (execute test.code t).pc := by
  refine ⟨observations test.code s, (by cases test <;> rw [Crypto.AES128CTR.RISCV64.observations_length] <;> decide), header_linked test s pcS imageS entryS, ?_, ?_⟩
  · rw [header_observations test s t (pcS.trans pcT.symm)]
    exact header_linked test t pcT imageT entryT
  · rw [(route_header test s).pc, (route_header test t).pc, pcS, pcT, header]

#print axioms header_branch_checked
#print axioms header_data
#print axioms header_linked
#print axioms header_observations
#print axioms header_paired

end Crypto.BlsG2Uncompress.RISCV64
