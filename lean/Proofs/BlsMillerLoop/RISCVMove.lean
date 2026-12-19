import Proofs.BlsMillerLoop.RISCVWord
import Proofs.BlsFp12CyclotomicPow.RISCVBoundaryPublic

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle observations observations_length execute
  loopObservations loopObservations_length copy_public)

def transferTrace (s : CPU) (sq : Bool) :=
  observations (setCopy sq) s ++ loopObservations copyCycle 72 (execute (setCopy sq) s)

theorem transfer_length (s : CPU) (sq : Bool) : (transferTrace s sq).length = 435 := by
  rw [transferTrace,List.length_append,observations_length,loopObservations_length]
  rfl

theorem transfer_public {s t : CPU} {b : Buffers}
    (pc : s.pc = t.pc) (a : Pointers b s) (d : Pointers b t) (sq : Bool) :
    transferTrace s sq = transferTrace t sq := by
  obtain ⟨src,dst,cnt,next,_⟩ := set_copy a sq
  obtain ⟨src2,dst2,cnt2,next2,_⟩ := set_copy d sq
  rw [pc] at next
  have h := copy_public 72 (next.trans next2.symm) (src.trans src2.symm) (dst.trans dst2.symm)
    (cnt.trans cnt2.symm)
  rw [transferTrace,transferTrace,h.1]
  congr 1
  have seen (u : CPU) : observations (setCopy sq) u =
      [[Crypto.RISCV64.Access.fetch u.pc (if sq then 2 else 4)],
       [Crypto.RISCV64.Access.fetch (u.pc + (if sq then 2#64 else 4#64)) 2],
       [Crypto.RISCV64.Access.fetch (u.pc + (if sq then 2#64 else 4#64) + 2#64) 4]] := by
    cases sq <;> rfl
  rw [seen,seen,pc]

#print axioms transfer_length
#print axioms transfer_public

end Crypto.BlsMillerLoop.RISCV64
