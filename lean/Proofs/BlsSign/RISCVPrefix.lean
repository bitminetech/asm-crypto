import Proofs.BlsSign.RISCVFront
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

inductive Prefix (base : Address) : CPU → List (List Access) → CPU → Prop where
  | run {a s t e f} (front : Replay base a e s)
      (parser : Native base s f t) : Prefix base a (e ++ f) t

theorem Front.parsed_pair (x : Front l msg dst base a) (y : Front l msg dst base b)
    (stack : a.reg 2 = b.reg 2)
    (ok : accepted (inputKey l a) = accepted (inputKey l b)) :
    ∃ s t e, List.length e ≤ 148 ∧ Prefix base a e s ∧ Prefix base b e t ∧
      Parsed l msg base a s ∧ Parsed l msg base b t := by
  obtain ⟨e,len,left,right⟩ := x.begin_pair y stack
  have v := x.entry.inputs.room
  have w := y.entry.inputs.room
  obtain ⟨f,i,j⟩ := Installed.pair x.launched y.launched v w x.installed y.installed stack ok
  have even := (x.entry.code _ (.refl _)).align
  have p := x.launched.parse v x.installed.access even
  have q := y.launched.parse w y.installed.access even
  have n := i.length
  exact ⟨_,_,_,by rw [List.length_append];omega,.run left i,.run right j,p,q⟩

#print axioms Front.parsed_pair

end Crypto.BlsSign.RISCV64.Stages
