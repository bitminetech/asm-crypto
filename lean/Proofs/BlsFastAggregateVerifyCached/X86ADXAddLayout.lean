import Proofs.BlsG1AddAffine.X86ADXAmbient
import Proofs.BlsFastAggregateVerifyCached.X86AddCall
import Proofs.BlsFastAggregateVerifyCached.Addition

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


namespace ADX

open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Double (pointRegion onCurve)
open Crypto.BlsAggregateKeys (Operands exact_point)
open Crypto.BlsG1AddAffine (inputRegion)
open Crypto.BlsG1AddAffine.X86_64.ADX (layout stackRegion)
open Crypto.BlsG1AddAffine.X86_64.ADX.Ambient (Call)
variable {q : G1 Fp} (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (curve : onCurve point) (ok : G1.keyValidatePoint (keys i) = .ok q)
  (z : Adding l msg base true a n i j keys c point q s t)

include z v hi in
theorem add_layout :
    AddLayout l (stack a) i (layout t) (stackRegion t) :=
  v.add_layout hi z.first z.second z.output (len := 1288) (by change 1288 ≤ 3768;decide)
    (by rw [stackRegion,z.childStack];rfl)

include z curve ok in
theorem add_operands : Operands (layout t) (memory t) point (keys i) q :=
  operands curve ok z.acc z.xbytes z.ybytes

open Crypto.BlsG1AddAffine.X86_64.ADX (linkRegion)

include z in
theorem link_region : linkRegion t = (stack a).returnSlot := by
  rw [linkRegion,z.childStack]
  rfl

include z v in
theorem link_valid : (linkRegion t).Valid := by
  rw [link_region z,← Stack.slice_link]
  exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid v.room) (by change 3768+8 ≤ 4152;decide)

include z v in
theorem stack_link : (stackRegion t).Disjoint (linkRegion t) := by
  rw [link_region z,stackRegion,z.childStack]
  exact Stack.child_link v.room (len := 1288) (by change 1288 ≤ 3768;decide)

include z v in
theorem output_link : (pointRegion (layout t).destination).Disjoint (linkRegion t) := by
  have eq : pointRegion (layout t).destination = temporary (stack a) := by
    change pointRegion (t.regs.get .rdx) = _
    rw [z.output];rfl
  rw [eq,link_region z]
  exact fun p h => Stack.link_local v.room p ⟨h.2,v.temp.2 p h.1⟩

end ADX

#print axioms ADX.add_layout
#print axioms ADX.add_operands
#print axioms ADX.link_region
#print axioms ADX.link_valid
#print axioms ADX.stack_link
#print axioms ADX.output_link

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
