import Proofs.KzgVerifyCellKzgProofBatch.RISCVCommitmentPair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)

variable {c : Context} {l : Layout} {v : Input} {s t u : CPU} {p : Prefix}
  {key : KZGCommitment} {x : Point}



theorem Visit.accept {env m test args body f} (h : Visit c l v t p s env m test args body f u)
    (bytes : v.commitments[p.size]'h.invoke.lt = key.bytes)
    (ok : validateKzgG1Point key.bytes = .ok x) :
    u.reg 10 = 0 ∧ Validated l v t p key (after (keyRow l v p) c (tested .commitments s) u) :=
  accepted h.segment h.invoke.start h.invoke.site h.invoke.here.test.1 h.invoke.lt
    h.invoke.here.checked h.invoke.here.test.2 bytes ok

theorem Visit.reject {e : EthLib.Cryptography.Kzg.KzgError}
    {env m test args body f} (h : Visit c l v t p s env m test args body f u)
    (bad : validateKzgG1Point (v.commitments[p.size]'h.invoke.lt) = .error e) :
    u.reg 10 = 5 ∧ reference v = (13,none) :=
  rejected h.segment h.invoke.start h.invoke.site h.invoke.here.test.1 h.invoke.lt bad

theorem Visit.returned {env m test args body f} (h : Visit c l v t p s env m test args body f u) :
    (after (keyRow l v p) c (tested .commitments s) u).reg 2 = (stack t).body :=
  h.segment.stack.trans h.invoke.here.test.1.bind.sp

structure Branch (c : Context) (s : CPU) : Prop where
  image : Installed c s

theorem Visit.branch {ok : Bool} {env m test args body f} (h : Visit c l v t p s env m test args body f u)
    (b : Branch c (after (keyRow l v p) c (tested .commitments s) u)) (status : u.reg 10 = if ok then 0 else 5) :
    Return c .commitments ok (after (keyRow l v p) c (tested .commitments s) u) :=
  h.segment.gate (ok := ok) b.image status

#print axioms Visit.accept
#print axioms Visit.reject
#print axioms Visit.returned
#print axioms Visit.branch
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Commitments
