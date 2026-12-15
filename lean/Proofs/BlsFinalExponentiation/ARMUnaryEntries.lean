import Proofs.BlsFinalExponentiation.ARMGrants

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.BlsFp12Conjugate (Word readLimbs)
open Crypto.BlsFp12Mul (whole isCanonical coefficientAt)
open Crypto.BlsFp12Frobenius (laneAddr)
open Crypto.BlsFp6Neg (readFp2 readFp6 coefficientRegion coefficientOffset gatherFp6)
open Crypto.HMACSHA256 (stackRegion_valid)
open Arm64 (State)

variable {base : Word} {l : Layout} {st : Stage} {s : State}

theorem Launch.save (h : Launch base l st s) :
    (s.sp - 96#64) &&& 15#64 = 0#64 :=
  BlsFp12CyclotomicPow.ARM64.save_alignment _ (by simpa [State.spAligned] using h.alignedSP)

theorem halves {m : Arm64.Memory} {addr : Word} (can : isCanonical m addr) :
    (readLimbs m addr).canonical := by
  have a := can 0
  have b := can 1
  simp [coefficientAt] at a b
  exact ⟨a,b⟩

theorem lanes {m : Arm64.Memory} {addr : Word} (can : isCanonical m addr) (i : Fin 6) :
    (readFp2 m (laneAddr addr i)).canonical := by
  have a := can 0
  have upper := can 1
  obtain ⟨a,b,c⟩ := a
  obtain ⟨d,e,f⟩ := upper
  fin_cases i <;> simp [coefficientAt, laneAddr, readFp6, coefficientRegion, coefficientOffset,
    gatherFp6, BitVec.add_assoc] at a b c d e f ⊢
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f

theorem Launch.conjugate (h : Launch base l st s) (op : st.site.op = .conjugate) :
    CallReady base s .conjugate := by
  have a := h.storage.placement
  have input := h.readable (n := 96) (by decide) h.arg0
  have dst : s.readReg64 .x1 = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have result := h.readable (n := 96) (by decide) dst
  have out := h.writable dst
  have stack := h.frame (n := 96) (by decide)
  have pc : s.pc = conjugateBase base := by
    rw [h.pc,op]
    rfl
  refine ⟨⟨s,pc,h.live,h.storage.loaded (.conjugate .wrapper),h.storage.loaded (.conjugate .callee),
    h.alignedSP,h.save,h.returnAligned,input.aligned,result.aligned,a.conjAligned,
    input.valid,result.valid,stackRegion_valid _ 96 (Nat.le_trans (by decide) h.available),
    a.code (.conjugate .wrapper),a.code (.conjugate .callee),a.conj,h.separate dst,
    disjoint_rev input.apart,disjoint_rev result.apart,
    stack.away (fun _ hit => .conjugate hit),out.away (fun _ hit => .conjugate hit),
    stack.image (.conjugate .wrapper),stack.image (.conjugate .callee),
    out.image (.conjugate .wrapper),out.image (.conjugate .callee),
    halves h.canonical,h.storage.data.conjugate,input.read,out.write,h.readFrame (n := 96) (by decide),
    stack.write,fun p hit => h.storage.tables p (.conjugate hit)⟩,rfl⟩

theorem child_aligned (addr : Word) (n : Int) (aligned : addr.toNat % 8 = 0)
    (offset : (BitVec.ofInt 64 n).toNat % 8 = 0) :
    (addr + BitVec.ofInt 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned, offset]

theorem Launch.frobenius (h : Launch base l st s) (op : st.site.op = .frobenius) :
    CallReady base s .frobenius := by
  have a := h.storage.placement
  have input := h.readable (n := 576) (by decide) h.arg0
  have dst : s.readReg64 .x1 = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have result := h.readable (n := 576) (by decide) dst
  have out := h.writable dst
  have stack := h.frame (n := 576) (by decide)
  have pc : s.pc = frobeniusBase base := by
    rw [h.pc,op]
    rfl
  have z := h.storage.data.frobenius
  have sp : (s.sp - 192#64).toNat % 16 = 0 := by
    have mask := congrArg BitVec.toNat (Crypto.BlsFpToBytes.ARM64.stack_aligned_sub s.sp 192#64 (eq_of_beq h.alignedSP) (by decide))
    rw [BitVec.toNat_and] at mask
    change (s.sp - 192#64).toNat &&& (2^4 - 1) = 0 at mask
    rwa [Nat.and_two_pow_sub_one_eq_mod] at mask
  have aligned := child_aligned base arm64FrobeniusDelta a.aligned (by decide)
  exact ⟨⟨⟨s,pc,h.live,fun i => h.storage.loaded (.frobenius i),fun i => a.code (.frobenius i),
    a.frobTable,stackRegion_valid _ 576 (Nat.le_trans (by decide) h.available),input.valid,result.valid,
    fun i => stack.image (.frobenius i),disjoint_rev input.apart,disjoint_rev result.apart,
    fun i => stack.away (fun _ hit => .frobenius i hit),fun i => out.image (.frobenius i),
    fun i => out.away (fun _ hit => .frobenius i hit),h.separate dst,lanes h.canonical,
    z.tableWords,z.offsets,z.degrees,z.negValue,z.modulusValue,z.inverseValue,z.squareValue,
    fun i p hit => h.storage.tables p (.frobenius i hit),input.read,
    h.readFrame (n := 576) (by decide), stack.write,out.write,h.alignedSP,h.save,sp,
    a.powersAligned,a.constantsAligned,input.aligned,result.aligned,h.returnAligned⟩,
    four_of_eight _ aligned⟩,rfl⟩

end Crypto.BlsFinalExponentiation.ARM64
