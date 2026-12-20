import Proofs.BlsFastAggregateVerifyCached.RISCVValidationImage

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

variable (img : ValidationImage (validator base) sc x)

include z v hi img in
theorem Validating.after (live : Live sc ma t x)
    (walk : Path (scopeAt (validator base) x) (nested ctx img.included tick).schedule 0 ma x e mb y)
    (r : BlsKeyValidatePoint.RISCV64.Result (validator base) x y) :
    Validated l msg base a n i j keys c point (keyAfter (scopeAt (validator base) x) t y) := by
  let u := keyAfter (scopeAt (validator base) x) t y
  have reg (j : Crypto.RISCV64.Reg) : x.reg j = t.reg j := by simp only [CPU.reg,live.agree.registers]
  obtain ⟨_,sp,_,dest,link⟩ := z.inputs live.agree
  have output : callerOutput x = temporary (stack a) := by rw [callerOutput,dest];rfl
  have child : Child (stack a) (memory t) (memory u) := by
    apply Child.of_depth (len := 2768) (by change 2768 ≤ 4080;decide) v.room
      (key_retained img.included live.agree walk.run)
    intro p away outside
    apply key_outside
    intro hit
    rcases hit with h|h
    · rw [fullStack,sp] at h
      exact away h
    · rw [output] at h
      exact outside h
  have data := child.preserve v z.data
  have keep := child.saved v z.saved (off := 288) (len := 112) (by decide) rfl
  have res := z.resident
  have current : Resident l msg a (n+1) j u := by
    refine ⟨?_,r.stack.trans ((reg _).trans (z.entry.stack.trans res.sp)),fun p h => (keep p h).trans (res.saved p h),?_,?_⟩
    · exact ⟨(r.saved (frameSlot 2) (by decide)).trans ((reg _).trans (z.entry.r9.trans res.regs.key)),
      (r.saved (frameSlot 3) (by decide)).trans ((reg _).trans (z.entry.r18.trans res.regs.cursor)),
      (r.saved (frameSlot 4) (by decide)).trans ((reg _).trans (z.entry.r19.trans res.regs.cache)),
      (r.saved (frameSlot 5) (by decide)).trans ((reg _).trans (z.entry.r20.trans res.regs.message)),
      (r.saved (frameSlot 6) (by decide)).trans ((reg _).trans (z.entry.r21.trans res.regs.signature)),
      (r.saved (frameSlot 7) (by decide)).trans ((reg _).trans (z.entry.r22.trans res.regs.work)),
      (r.saved (frameSlot 8) (by decide)).trans ((reg _).trans (z.entry.r23.trans res.regs.output)),
      (r.saved (frameSlot 9) (by decide)).trans ((reg _).trans (z.entry.r24.trans res.regs.remaining))⟩
    · exact r.gp.trans ((reg _).trans (z.entry.r3.trans res.fixed.gp))
    · exact r.tp.trans ((reg _).trans (z.entry.r4.trans res.fixed.tp))
  have same := z.public_key v hi live.agree img
  refine ⟨r.pc.trans link,current,?_,?_,r.status.trans (congrArg BlsKeyValidatePoint.status same),data,?_⟩
  · exact (r.saved (frameSlot 11) (by decide)).trans ((reg _).trans (z.entry.r26.trans z.cache))
  · exact (r.saved (frameSlot 10) (by decide)).trans ((reg _).trans (z.entry.r25.trans z.key))
  · intro p hp
    have found := r.point p (by rw [same,← data.table.key i hi];exact hp)
    rw [dest] at found
    have eq : Unchanged y.mem u.mem (temporary (stack a)) := by
      intro ptr inside
      exact key_inside t y ptr (show (scopeAt (validator base) x).exclusive ptr from
        .inr (by rw [output];exact inside))
    exact (BlsCoreVerify.keep_g1 (p := (temporary (stack a)).base) v.temp.1 eq).trans found

#print axioms Validating.after

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
