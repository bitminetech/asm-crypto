import Proofs.BlsCoreVerify.RISCVKeyReturn
import Proofs.BlsFastAggregateVerifyCached.RISCVValidated
import Proofs.BlsFastAggregateVerifyCached.Upper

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
variable {keys : KeyTable} {c d : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsKeyValidatePoint.RISCV64 (scopeAt fullStack callerInput callerOutput Resources Path)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (ValidationImage keyAfter key_inside key_outside
  key_retained key_resumed Scheduled Allowed)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {sc : BorrowScope} {ctx : Ambient sc} {j tick : Nat} {ma mb : Machine} {x y u : CPU}
  {e : Trace} (v : Space l (stack a) msg dst)
  (z : Validating l msg base a n i j keys c point s t)
  (hi : l.table.reads i) (agree : BorrowAgreement sc.protected t x)

def validator (base : Addr) := base + BitVec.ofInt 64 CallSite.validate.delta

variable (img : ValidationImage (validator base) sc x)

include z agree in
theorem Validating.inputs :
    x.pc = validator base ∧ x.reg 2#5 = (stack a).child ∧ x.reg 10#5 = (l.table.input i).base ∧
    x.reg 11#5 = (temporary (stack a)).base ∧ x.reg 1#5 = base + 274#64 := by
  have eq (j : Crypto.RISCV64.Reg) : x.reg j = t.reg j := by simp only [CPU.reg,agree.registers]
  exact ⟨agree.pc.symm.trans z.entry.pc,(eq _).trans z.childStack,(eq _).trans z.input,
    (eq _).trans z.output,(eq _).trans z.entry.link⟩

include z v hi agree img in
theorem Validating.public_key : callerBytes x = keys i := by
  refine Eq.trans ?_ z.bytes
  have reg := (z.inputs agree).2.2.1
  have valid : (callerInput x).Valid := by
    rw [callerInput,reg]
    exact (v.valid.table.single hi).input_valid ((Table.active hi.2).mpr rfl)
  apply Vector.ext
  intro j hj
  simp only [callerBytes,BlsG1Uncompress.ARM64.readMemoryBytes,Vector.getElem_ofFn]
  rw [z.input,← reg]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ (img.included.protectedAt _
    (.inl (.inr (.inr (.inr (caller_region_contains_offset _ valid j hj))))))).symm)

include z v hi agree img in
theorem Validating.resources (aligned : (a.reg 2#5).toNat % 16 = 0) (env : Ambient sc) :
    Resources (validator base) x := by
  obtain ⟨_,sp,src,out,_⟩ := z.inputs agree
  have cap : 2768 ≤ (stack a).depth := by change 2768 ≤ 4080;decide
  have st : fullStack x = stackRegion (stack a).child 2768 := by rw [fullStack,sp];rfl
  have r : callerInput x = l.table.input i := by rw [callerInput,src];rfl
  have d : callerOutput x = temporary (stack a) := by rw [callerOutput,out];rfl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,img.readInput,img.readStack,img.writeStack,img.writeOutput⟩,
    img.wrapper,img.suffix,img.placement,img.aligned,img.parser,img.subgroup,img.separated,
    fun ptr hit => env.ram ptr (img.included.protectedAt ptr hit),img.link⟩
  · rw [sp]
    exact cap.trans (Stack.available v.room)
  · rw [sp]
    have room : 4480 ≤ (a.reg 2#5).toNat := v.room
    change (a.reg 2#5 - 400#64 - 0#64).toNat % 16 = 0
    rw [BitVec.sub_zero,BitVec.toNat_sub_of_le (by change 400 ≤ (a.reg 2#5).toNat;omega)]
    change ((a.reg 2#5).toNat - 400) % 16 = 0
    omega
  · rw [src];exact (v.valid.table.single hi).input_aligned i
  · rw [out];exact Crypto.BlsMillerLoop.aligned_plus v.aligned (n := 144) (by decide)
  · rw [r];exact (v.valid.table.single hi).input_valid ((Table.active hi.2).mpr rfl)
  · rw [d];exact v.temp.1
  · rw [st,r]
    exact fun ptr hit => v.key i hi ptr ⟨Stack.child_in v.room cap ptr hit.1,hit.2⟩
  · rw [st,d]
    exact fun ptr hit => Stack.child_local v.room cap ptr ⟨hit.1,v.temp.2 ptr hit.2⟩
  · rw [d,r]
    exact fun ptr hit => v.key i hi ptr ⟨Stack.local_in v.room ptr (v.temp.2 ptr hit.1),hit.2⟩

#print axioms Validating.inputs
#print axioms Validating.public_key
#print axioms Validating.resources

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
