import Proofs.BlsPairingCheck.X86Header

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)

open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
omit [FeatureProfile] in
theorem length_limit (s : X86.Cpu) : (lengthEvents s).length ≤ 3 := by
  exact (by decide : 1 ≤ 3)

variable {other : X86.Cpu} {rights : Authority}

omit [FeatureProfile] in
theorem length_public
    (p : Pointers l i 0 0 s) (q : Pointers l i 0 0 t) (pc : s.rip = t.rip) :
    lengthEvents s = lengthEvents t := by
  simp [lengthEvents,lengthCode,finalArgs,observations,observed,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,p.work,q.work,pc]

#print axioms length_limit
#print axioms length_public

end Crypto.BlsPairingCheck.X86_64
