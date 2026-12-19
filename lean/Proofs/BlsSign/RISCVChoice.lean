import Proofs.BlsSign.RISCVPrefix
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)

inductive Choice (base : Address) : CPU → List (List Access) → CPU → Prop where
  | run {a s t e f} (prefixRun : Prefix base a e s)
      (branch : Replay base s f t) : Choice base a (e ++ f) t

theorem Front.decided_pair (x : Front l msg dst base a) (y : Front l msg dst base b)
    (stack : a.reg 2 = b.reg 2)
    (ok : accepted (inputKey l a) = accepted (inputKey l b)) :
    ∃ s t e, List.length e ≤ 150 ∧ Choice base a e s ∧ Choice base b e t ∧
      Decided l msg base a s ∧ Decided l msg base b t := by
  obtain ⟨s,t,e,len,left,right,h,k⟩ := x.parsed_pair y stack ok
  have p := x.entry
  have q := y.entry
  have i := status_replay (base := base) false s h.pc (p.image _ h.frame.view) (p.code _ h.frame.view)
  have j := status_replay (base := base) false t k.pc (q.image _ k.frame.view) (q.code _ k.frame.view)
  exact ⟨_,_,_,by rw [List.length_append];change e.length + 1 ≤ 150;omega,
    .run left i,.run right j,h.decide_key,k.decide_key⟩

#print axioms Front.decided_pair

end Crypto.BlsSign.RISCV64.Stages
