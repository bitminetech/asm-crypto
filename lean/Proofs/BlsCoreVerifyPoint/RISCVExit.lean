import Proofs.BlsCoreVerifyPoint.RISCVRelease
import Proofs.BlsCoreVerifyPoint.RISCVParseRoute

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}


theorem AtExit.restore (p : Entry l msg dst base a) (h : AtExit l msg base a s)
    (fixed : BlsXmd.RISCV64.Plain a s) : Exit a s :=
  ⟨spill_valid p.inputs.space,h.1.regs.stack,spill_kept p.inputs.space p.capture h.1.trail,
    fixed.gp,fixed.tp⟩

structure Outcome (l : Layout) (a s : CPU) : Prop where
  abi : BlsXmd.RISCV64.ABI a s
  pc : s.pc = a.reg 1
  result : Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  effect : Effect l (stack a) (memory a) (memory s)

theorem AtExit.outcome (p : Entry l msg dst base a) (h : AtExit l msg base a s)
    (z : Exit a s) : Outcome l a (returned s) := by
  have eq : memory (returned s) = memory s := by
    exact (returned_effect s).2.2
  exact ⟨z.abi,z.returned_pc p.aligned,by rw [eq];exact h.2,by rw [eq];exact h.1.effect p⟩

#print axioms AtExit.restore
#print axioms AtExit.outcome

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
