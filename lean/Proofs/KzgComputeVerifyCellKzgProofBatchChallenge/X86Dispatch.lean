import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Replay

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called)
open Crypto.Keccak256 (byteLength)

inductive CallSite where
  | validate
  | indices
  | proof
  | parse
  | hash
  | encode
  deriving DecidableEq

namespace CallSite

def offset : CallSite → Nat
  | .validate => x86ValidateCall
  | .indices => x86IndicesCall
  | .proof => x86ProofCall
  | .parse => x86ParseCall
  | .hash => x86HashCall
  | .encode => x86EncodeCall

def delta : CallSite → Int
  | .validate => x86ValidateDelta
  | .indices => x86IndicesDelta
  | .proof => x86ValidateDelta
  | .parse => x86ParseDelta
  | .hash => x86HashDelta
  | .encode => x86EncodeDelta

def target (c : CallSite) (base : BitVec 64) := base + BitVec.ofInt 64 c.delta
def link (c : CallSite) (base : BitVec 64) := base + BitVec.ofNat 64 (c.offset + 5)

theorem checked (c : CallSite) :
    decodeAt c.offset = some (callAt c.offset c.delta) := by
  cases c
  · exact fragments.validateCallOK
  · exact fragments.indicesCallOK
  · exact fragments.proofCallOK
  · exact fragments.parseCallOK
  · exact fragments.hashCallOK
  · exact fragments.encodeCallOK

def child (c : CallSite) (base : Val) (s : Cpu) := called base c.offset c.delta s

theorem dispatch (c : CallSite) (base : Val) (s : Cpu) (a : Authority)
    (pc : s.rip = base + BitVec.ofNat 64 c.offset) (live : s.ms = none)
    (valid : canonical (c.target base) = true)
    (code : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base a)
    (slot : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (mainFamily base) a s
      [(s.rip,callAt c.offset c.delta,[⟨true,s.regs.get .rsp-8#64,8⟩])] (c.child base s) :=
  child_call_replay s c.offset c.delta pc live valid code rights c.checked
    (by cases c <;> decide +kernel) (by cases c <;> decide +kernel) slot

#print axioms dispatch
end CallSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
