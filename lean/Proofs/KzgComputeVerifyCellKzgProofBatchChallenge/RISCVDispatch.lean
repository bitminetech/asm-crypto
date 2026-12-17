import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVReplay

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (checkFragment Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations execute)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall call_effect)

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
  | .validate => riscvValidateCall
  | .indices => riscvIndicesCall
  | .proof => riscvProofCall
  | .parse => riscvParseCall
  | .hash => riscvHashCall
  | .encode => riscvEncodeCall

def delta : CallSite → Int
  | .validate => riscvValidateDelta
  | .indices => riscvIndicesDelta
  | .proof => riscvValidateDelta
  | .parse => riscvParseDelta
  | .hash => riscvHashDelta
  | .encode => riscvEncodeDelta

def target (c : CallSite) (base : BitVec 64) := base + BitVec.ofInt 64 c.delta
def link (c : CallSite) (base : BitVec 64) := base + BitVec.ofNat 64 (c.offset + 4)

theorem checked (c : CallSite) :
    checkFragment referenceImages () c.offset [linkedCall c.delta c.offset] = true := by
  cases c
  · have h := fragments.validateCallOK
    rw [validateCall_bytes] at h
    exact h
  · have h := fragments.indicesCallOK
    rw [indicesCall_bytes] at h
    exact h
  · have h := fragments.proofCallOK
    rw [proofCall_bytes] at h
    exact h
  · have h := fragments.parseCallOK
    rw [parseCall_bytes] at h
    exact h
  · have h := fragments.hashCallOK
    rw [hashCall_bytes] at h
    exact h
  · have h := fragments.encodeCallOK
    rw [encodeCall_bytes] at h
    exact h

def child (c : CallSite) (s : CPU) := execute [linkedCall c.delta c.offset] s

theorem dispatch (c : CallSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 c.offset)
    (loaded : Loaded (images base) s.mem)
    (code : CodeGrants riscvInstructions base s) :
    Replay (images base) s (observations [linkedCall c.delta c.offset] s) (c.child s) := by
  apply Crypto.RISCV64.Linked.fragment_replay ((relocate base _ _).trans c.checked) pc loaded code
  simp [linkedCall,Crypto.X25519.Invert.RISCV64.DataGrants,
    Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses]

theorem effect (c : CallSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 c.offset) :
    let u := c.child s
    u.pc = c.target base ∧ u.reg 1#5 = c.link base ∧ u.reg 2#5 = s.reg 2#5 ∧
    u.reg 10#5 = s.reg 10#5 ∧ u.reg 11#5 = s.reg 11#5 ∧ u.reg 12#5 = s.reg 12#5 ∧
    u.mem = s.mem := call_effect s base c.delta c.offset pc

#print axioms dispatch
end CallSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
