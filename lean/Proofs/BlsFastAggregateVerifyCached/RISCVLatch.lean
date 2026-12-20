import Proofs.BlsFastAggregateVerifyCached.RISCVMovePair

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Shift

open Crypto.Baseline (Address)
open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.BlsAggregateKeys.RISCV64 (copied Copied repeatWord transferTrace transfer_public copy_prefix transfer testLimit)

open Crypto.RISCV64 (CPU Addr Access)

open Crypto.Poly1305.RISCV64 (CodeGrants)

open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)

def latchCode := [scalar (.addi 24 24 18446744073709551615#64) 2,scalar (.branch .ne 24 0 18446744073709551400#64) 4]

theorem latch_checked : checkFragment 380 latchCode = true := by decide +kernel

def remaining (s : CPU) := s.reg 24#5 - 1#64

def latched (s : CPU) :=
  let t := s.put 24 (remaining s)
  {t with pc := s.pc + if remaining s = 0#64 then 6#64 else 18446744073709551402#64}

theorem latch_effect (s : CPU) : runDecoded latchCode s = latched s := by
  by_cases h : s.regs[24] + 18446744073709551615#64 = 0#64
  all_goals simp (config := {decide := true}) [latchCode,runDecoded,latched,remaining,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.put,CPU.advance,CPU.reg,BitVec.sub_eq_add_neg,BitVec.add_assoc,h]

def latchTrace (s : CPU) : List (List Access) := [[.fetch s.pc 2],[.fetch (s.pc+2#64) 4]]

theorem latch_path (s : CPU) {base : Address} (pc : s.pc = base+380#64)
    (image : CodeLoadedAt base s) (code : CodeGrants riscvInstructions base s) :
    Replay base s (latchTrace s) (latched s) := by
  rw [← latch_effect]
  exact fragment_replay latch_checked pc image code ⟨rfl,rfl,trivial⟩

#print axioms latch_checked
#print axioms latch_effect
#print axioms latch_path

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Shift
