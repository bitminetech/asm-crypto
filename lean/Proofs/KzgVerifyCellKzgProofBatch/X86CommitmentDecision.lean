import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentPair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : Cpu} {p : Prefix}
  {key : KZGCommitment} {x : Point}



theorem Visit.accept {test args body} (h : Visit c l v t p s test args body u)
    (bytes : v.commitments[p.size]'h.invoke.lt = key.bytes)
    (ok : validateKzgG1Point key.bytes = .ok x) :
    u.regs.get .rax = 0 ∧ Validated l v t p key u :=
  accepted h.segment h.invoke.start h.invoke.here.test.1 h.invoke.lt
    h.invoke.here.checked h.invoke.here.test.2 bytes ok

theorem Visit.reject {e : EthLib.Cryptography.Kzg.KzgError}
    {test args body} (h : Visit c l v t p s test args body u)
    (bad : validateKzgG1Point (v.commitments[p.size]'h.invoke.lt) = .error e) :
    u.regs.get .rax = 5 ∧ reference v = (13,none) :=
  rejected h.segment h.invoke.start h.invoke.here.test.1 h.invoke.lt bad

theorem Visit.returned {test args body} (h : Visit c l v t p s test args body u) :
    u.regs.get .rsp = (stack t).body :=
  h.segment.stack.trans h.invoke.here.test.1.bind.sp

structure Branch (c : Context) (s : Cpu) : Prop where
  image : Installed c s
  canonicalPC : canonical (s.rip + delta .commitments) = true
  rights : Grants c .commitments .resultTest s

theorem Visit.branch {ok : Bool} {test args body} (h : Visit c l v t p s test args body u)
    (b : Branch c u) (status : u.regs.get .rax = if ok then 0 else 5) :
    Return c .commitments ok u :=
  h.segment.gate (ok := ok) b.image b.canonicalPC b.rights status

#print axioms Visit.accept
#print axioms Visit.reject
#print axioms Visit.returned
#print axioms Visit.branch
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
