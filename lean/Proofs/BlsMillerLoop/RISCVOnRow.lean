import Proofs.BlsMillerLoop.RISCVSweepKeep
import Proofs.BlsMillerLoop.PassFrame

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def remaining (s : Crypto.RISCV64.CPU) := s.reg 24

structure OnRow (b : Buffers) (i : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  position : s.reg 23 = b.row i
  left : remaining s = BitVec.ofNat 64 (b.count - i)

variable {s t : Crypto.RISCV64.CPU} {b : Buffers} {k : Stack} {base : Word} {phase : Sweep} {i : Nat}

theorem OnRow.keep (h : OnRow b i s) (c : Carried s t) : OnRow b i t :=
  ⟨c.s23.trans h.position,
    c.s24.trans h.left⟩

theorem Advanced.onRow (h : Advanced phase base b i s t) : OnRow b (i+1) t :=
  ⟨h.row,h.count⟩

theorem Advanced.write (h : Advanced phase base b i s t) :
    CounterWrite k (memory s) (memory t) := by
  rw [h.mem]
  exact fun _ _ => rfl

#print axioms OnRow.keep
#print axioms Advanced.onRow
#print axioms Advanced.write

end Crypto.BlsMillerLoop.RISCV64
