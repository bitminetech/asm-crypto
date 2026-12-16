import Proofs.KzgComputeChallenge.RISCVHashKeep

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view_mem restricted_read64)

def Digest (s v : CPU) (size : Nat) :=
  toLE 32 (readLimbs v.mem (buffers s size).digest.base).value =
    Crypto.Kzg.Challenge.referenceBytes (inputBlob s) (commitment s)

theorem resume_hash {image : HashImage} {load : HashLoad image c}
    {env : Environment rom base s size} {m n : Machine} {events : Trace} (a : Hashing c u)
    (run : HashRun (m := m) load a env tick events n v) :
    Digest s v size ∧ Resume s s v ∧ v.pc = base + 130#64 ∧
    v.reg 20#5 = (buffers s size).output.base ∧ v.reg 21#5 = (buffers s size).poly.base := by
  have result := run.result
  refine ⟨?_,a.anchor.after ⟨result.stack.trans a.args.stack,result.fixed _ (.inl rfl),result.fixed _ (.inr rfl)⟩,
    result.pc.trans a.link,(result.saved 5).trans a.dest,(result.saved 6).trans a.poly⟩
  unfold Digest
  rw [← a.args.result_area]
  have eq := result.value
  simp only [view_mem,readLimbs,restricted_read64] at eq
  exact eq

#print axioms resume_hash
end Crypto.Kzg.ComputeChallenge.RISCV64
