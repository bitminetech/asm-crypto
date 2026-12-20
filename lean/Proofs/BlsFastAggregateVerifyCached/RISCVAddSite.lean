import Proofs.BlsFastAggregateVerifyCached.RISCVAddImage
import Proofs.BlsFastAggregateVerifyCached.RISCVValidate
import Proofs.BlsFastAggregateVerifyCached.RISCVAdded

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Double (pointRegion onCurve)
open Crypto.BlsAggregateKeys (Operands exact_point)
open Crypto.BlsG1AddAffine (inputRegion)
open Crypto.BlsG1AddAffine.RISCV64 (layout stackRegion)
open Crypto.BlsG1AddAffine.RISCV64.Ambient (Call)
variable {q : G1 Fp} (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (curve : onCurve point) (ok : G1.keyValidatePoint (keys i) = .ok q)
  (z : Adding l msg base a n i j keys c point q s t)

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine RAMWindow)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsG1AddAffine.RISCV64 (scopeAt SamePublic traceBound SailPlacement extent)
open Crypto.BlsG1AddAffine.RISCV64.Ambient (Result SailExecution paired_scheduled)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun Path)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_retained key_resumed)
open Crypto.BlsG1Double (point_value)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {sc : BorrowScope} {ctx : Ambient sc} {tick : Nat} {ma mb : Machine} {x y u : CPU}
  {e : Trace}

structure AddSite (base : Address) (sc : BorrowScope) (x : CPU) : Prop extends AddImage base x where
  included : Included (scopeAt x) sc
  windows : ∀ j : BlsG1AddAffine.RISCV64.Image, RAMWindow (j.addr x) (byteLength j.bytes + 2)
  link : (x.reg 1).toNat % 2 = 0

variable (agree : BorrowAgreement sc.protected t x) (img : AddSite (adder base) sc x)

include agree in
theorem add_regs : layout x = layout t ∧ stackRegion x = stackRegion t ∧
    x.reg 1#5 = t.reg 1#5 ∧ x.reg 2#5 = t.reg 2#5 := by
  simp only [layout,stackRegion,CPU.reg,agree.registers,and_self]

include z v hi agree img curve ok in
theorem add_inputs : Operands (layout x) (memory x) point (keys i) q := by
  have areas := add_layout v hi z
  have lhs := (add_regs agree).1
  have keep (side : Bool) : Unchanged (memory t) (memory x) (inputRegion (layout t) side) := by
    intro p hit
    apply Eq.symm
    apply agree.memory
    apply img.included.protectedAt
    rw [← lhs] at hit
    exact .inl (.inr (.inr ⟨⟨side,hit⟩,fun h => areas.disjoint side p
      (by rw [← lhs];exact ⟨h,hit⟩)⟩))
  have ops := add_operands curve ok z
  rw [lhs]
  refine ⟨curve,ok,?_,?_⟩
  · rw [point_value,BlsCoreVerify.keep_g1 (p := (layout t).first) (areas.inputs false) (keep false),
      ← point_value]
    exact ops.first
  · have second (m : Nat) (hm : m + 48 ≤ 96) :
        readWords (memory x) ((layout t).second + BitVec.ofNat 64 m) =
        readWords (memory t) ((layout t).second + BitVec.ofNat 64 m) :=
      words_agree (memory x) (memory t)
        (slice_valid ⟨(layout t).second,96⟩ m 48 (areas.inputs true) hm (by decide))
        ((keep true).sub (slice_inside ⟨(layout t).second,96⟩ m 48 (areas.inputs true) hm (by decide)))
    have lo := second 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at lo
    refine Eq.trans ?_ ops.second
    have high := second 48 (by decide)
    rw [show BitVec.ofNat 64 48 = (48 : Addr) by rfl] at high
    simp only [BlsG1AddAffine.readAffine,lo,high]

include z v hi agree img curve ok in
theorem add_call (aligned : (a.reg 2#5).toNat % 16 = 0) :
    ∃ c : Call (adder base), c.cpu = x := by
  refine add_from_memory (agree.pc.symm.trans z.entry.pc) ?_ img.link
    (l := l) (a := a) (i := i) ?_ (add_inputs v hi curve ok z agree img) img.toAddImage
  · change (x.reg 2#5).toNat % 16 = 0
    rw [(add_regs agree).2.2.2,z.childStack]
    have room : 4480 ≤ (a.reg 2#5).toNat := v.room
    change (a.reg 2#5 - 400#64 - 0#64).toNat % 16 = 0
    rw [BitVec.sub_zero,BitVec.toNat_sub_of_le (by change 400 ≤ (a.reg 2#5).toNat;omega)]
    change ((a.reg 2#5).toNat - 400) % 16 = 0
    omega
  · rw [(add_regs agree).1,(add_regs agree).2.1]
    exact add_layout v hi z

def addEnvironment (call : Call (adder base)) (env : Ambient sc) (startTick : Nat)
    (live : Live sc ma t call.cpu) (site : AddSite (adder base) sc call.cpu) : call.Environment where
  schedule := (nested env site.included startTick).schedule
  event := (nested env site.included startTick).event
  permitted := (nested env site.included startTick).permitted
  machine := ma
  board := live.board
  initial := live.state
  placement := {
    held := ⟨fun j n hn => .inl (.inl ⟨j,caller_region_contains_offset (extent call.cpu j)
      (site.codeValid j) n hn⟩)⟩
    code := site.windows
    data := (nested env site.included startTick).ram
  }

#print axioms add_regs
#print axioms add_inputs
#print axioms add_call

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
