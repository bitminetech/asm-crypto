import Proofs.BlsFinalExponentiation.ARMProductEntries
import Proofs.BlsFinalExponentiation.ARMUnaryEntries

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word slice slice_valid slice_inside)
open Crypto.BlsFp12Mul (whole isCanonical)
open Crypto.HMACSHA256 (stackRegion_valid)
open Arm64 (State)

variable {base : Word} {l : Layout} {st : Stage} {s : State}

theorem Launch.power (h : Launch base l st s) {e : Exponent} (op : st.site.op = .power e) :
    CallReady base s (.power e) := by
  have a := h.storage.placement
  have input := h.readable (n := 3664) (by decide) h.arg0
  have dst : s.readReg64 .x2 = st.site.dst.address l := h.arg2 (by simp [Site.arg2, op])
  have word : s.readReg64 .x1 = tableBase base + BitVec.ofNat 64 e.offset := by
    simpa only [Site.arg1, op, Argument.address, Argument.base, Argument.offset, h.storage.table] using h.middle
  have result := h.readable (n := 3664) (by decide) dst
  have out := h.writable dst
  have stack := h.frame (n := 3664) (by decide)
  have pc : s.pc = powerBase base := by
    rw [h.pc,op]
    rfl
  have z := h.storage.data.power
  have bound : e.offset + 8 ≤ 24 := by cases e <;> decide
  have ex : BlsFp12CyclotomicPow.ARM64.exponentRegion s =
      slice (Region.mk (tableBase base) 24) e.offset 8 := by
    rw [BlsFp12CyclotomicPow.ARM64.exponentRegion, word]
    rfl
  have inside : ∀ p, (BlsFp12CyclotomicPow.ARM64.exponentRegion s).Contains p → Constant base p := by
    rw [ex]
    exact fun p hit => .exponent (slice_inside _ e.offset 8 a.exponents bound (by decide) p hit)
  have aligned : (s.readReg64 .x1).toNat % 8 = 0 := by
    rw [word, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, a.expAligned]
    cases e <;> decide
  have member := h.inputs.member _ op
  rw [← h.arg0] at member
  refine ⟨⟨⟨s,pc,child_aligned base arm64PowerDelta a.aligned (by decide),
    h.live,fun i => h.storage.loaded (.power i),fun i => a.code (.power i),
    a.powerTable,stackRegion_valid _ 3664 h.available,h.available,input.valid,result.valid,
    ?_,fun i => stack.image (.power i),fun i => stack.away (fun _ hit => .power i hit),
    disjoint_rev input.apart,disjoint_rev result.apart,stack.away inside,fun i => out.image (.power i),
    fun i => out.away (fun _ hit => .power i hit),out.away inside,aligned,
    h.separate dst,h.canonical,member,a.scalarAligned,a.productAligned,z.scalarMatch,z.productMatch,
    z.squareMatch,z.oneValue,z.modulusValue,z.squaresValue,
    fun i p hit => h.storage.tables p (.power i hit),input.read,
    fun p hit => h.storage.tables p (inside p hit),result.read,out.write,
    h.readFrame (n := 3664) (by decide),stack.write,h.alignedSP,input.aligned,result.aligned,h.returnAligned⟩,rfl⟩,?_⟩
  · rw [ex]
    exact slice_valid _ _ _ a.exponents bound (by decide)
  · change s.mem.read64 (s.readReg64 .x1) = _
    rw [word,h.storage.data.exponents]

theorem Launch.ready (h : Launch base l st s) : CallReady base s st.site.op := by
  cases op : st.site.op with
  | inverse => exact h.inverse op
  | conjugate => exact h.conjugate op
  | multiply r => exact h.multiply op
  | frobenius => exact h.frobenius op
  | power e => exact h.power op

theorem launch_pair {t : State} (a : Launch base l st s) (b : Launch base l st t)
    (sp : s.sp = t.sp) : Paired base l st.site s t :=
  child_pair a.toAtCall b.toAtCall sp a.ready b.ready

end Crypto.BlsFinalExponentiation.ARM64
