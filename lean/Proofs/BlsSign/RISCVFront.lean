import Proofs.BlsSign.RISCVNativeParser
import Proofs.BlsSign.RISCVShort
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

structure Front (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (a : CPU) : Prop where
  entry : Entry l msg dst base a
  installed : Installed base (launch base a)

theorem Front.launched (x : Front l msg dst base a) : Launched l msg base a (launch base a) :=
  x.entry.at_parser

theorem Front.begin_pair (x : Front l msg dst base a) (y : Front l msg dst base b)
    (stack : a.reg 2 = b.reg 2) :
    ∃ e, List.length e ≤ 25 ∧ Replay base a e (launch base a) ∧
      Replay base b e (launch base b) := by
  have p := x.entry
  have q := y.entry
  obtain ⟨e,len,left,right⟩ := Wrapper.capture_paired a b p.pc q.pc stack
    (p.image _ (.refl _)) (q.image _ (.refl _)) (p.code _ (.refl _)) (q.code _ (.refl _)) p.save q.save
  have u : Captured a (start a) := capture_effect a
  have v : Captured b (start b) := capture_effect b
  have ps : (start a).pc = base+36#64 := by rw [u.pc,p.pc]
  have pt : (start b).pc = base+36#64 := by rw [v.pc,q.pc]
  obtain ⟨f,n,i,j⟩ := invoke_paired .secret (start a) (start b) ps pt
    (p.image _ p.saved) (q.image _ q.saved) (p.code _ p.saved) (q.code _ q.saved)
  exact ⟨_,by rw [List.length_append,len];omega,left.append i,right.append j⟩

#print axioms Front.launched
#print axioms Front.begin_pair

end Crypto.BlsSign.RISCV64.Stages
