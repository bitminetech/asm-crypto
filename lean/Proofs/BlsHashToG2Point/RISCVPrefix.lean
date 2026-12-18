import Proofs.BlsHashToG2Point.RISCVLaunch

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.RISCV64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : CPU} {e f : List (List Access)}


theorem prefix_pair (p : Initial base sc g msg dst a) (q : Initial base sc g msg dst b) :
    ∃ s t e, List.length e ≤ 31 ∧ Path l base top sc a e s ∧ Path l base top sc b e t ∧
      HashStart base g msg dst a s ∧ HashStart base g msg dst b t := by
  obtain ⟨e,n,x,y⟩ := capture_pair p q
  obtain ⟨f,k,z,d⟩ := header_pair p q p.capture q.capture
  have l := p.calling
  have r := q.calling
  have i := l.ready
  have j := r.ready
  obtain ⟨log,h,p1,q1⟩ := invoke_paired .xmd _ _ l.pc r.pc i.loaded j.loaded i.code j.code
  refine ⟨_,_,(e ++ f) ++ log,?_,.append (.append x z) (.wrapper i p1),
    .append (.append y d) (.wrapper j q1),p.start l rfl,q.start r rfl⟩
  rw [List.length_append,List.length_append]
  omega

#print axioms prefix_pair

end Crypto.BlsHashToG2Point.RISCV64.Stages
