import Proofs.BlsSign.RISCVRestore
import Proofs.BlsSign.Result
import Proofs.BlsSkToPk.Input

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {a s t : CPU} {fast : Bool}

abbrev Output (l : Layout) (a s : CPU) :=
  Answer l (Crypto.Kzg.FrFromDigest.digestAt a.mem l.key) (a.reg 2) 3232 a.mem s.mem (s.reg 10#5)

structure Outcome (l : Layout) (a s : CPU) : Prop where
  answer : Output l a s
  abi : BlsXmd.RISCV64.ABI a s
  returned : s.pc = a.reg 1

theorem Exit.outcome (h : Exit a s) (answer : Output l a s)
    (aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1) : Outcome l a (returned s) := by
  obtain ⟨value,_,memory⟩ := returned_effect s
  refine ⟨?_,h.abi,h.returned_pc aligned⟩
  unfold Output
  rw [memory,value]
  exact answer

def shortExit (s : CPU) := ((afterGate s).advance 2).put 10#5 1#64

#print axioms Exit.outcome

end Crypto.BlsSign.RISCV64.Stages
