import Proofs.BlsFastVerify.RISCVActual

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_retained key_resumed
  Allowed Log Scheduled Realized)
open Crypto.BlsKeyValidatePoint.RISCV64 (native_agree_reg)

variable {sc : BorrowScope} {ctx other : Ambient sc} {tick : Nat} {m n m' n' : Machine}
  {x y z x' y' : CPU} {e : Trace} {log : Log}

open Crypto.BlsG1Compress.RISCV64 (scope clip SerialPath complete_pair limbs_view)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_mem)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsXmd.RISCV64 (Plain)

def encodeBase (base : Addr) := base + BitVec.ofInt 64 CallSite.compress.delta

structure EncodeSite (base : Addr) (sc : BorrowScope) (s : CPU) : Prop where
  placed : BlsG1Compress.RISCV64.FastVerifySite (encodeBase base) s
  included : Included (scope (encodeBase base) s) sc

theorem ToEncode.resume {ev : BlsG1Compress.RISCV64.Events} {aff bytes sign : CPU}
    (h : ToEncode l msg base a s t) (p : Entry l msg dst base a) (site : EncodeSite base sc t)
    (path : SerialPath (clip (h.caller p site.placed)) ev aff bytes sign)
    (ctx : Ambient sc) (tick : Nat) (now : Live sc m t x) :
    ∃ n u y, Segment ctx tick m x (nativeEvents ev.all) n u y ∧ AtCore l msg base a u ∧ Plain t u := by
  obtain ⟨n,u,y,step,r,access,frame⟩ := compress_actual path site.included ctx tick now
  have land := h.sent.landed
  let child := scope (encodeBase base) t
  have value := r.bytes
  change (readLimbs (restrictMem child u.mem) (BlsG1Compress.RISCV64.output t).base).bytes =
    BlsG1Compress.reference (BlsG1Compress.RISCV64.point (view child t)) at value
  have src : BlsG1Compress.RISCV64.point (view child t) = BlsG1Compress.RISCV64.point t := by
    simp only [BlsG1Compress.RISCV64.point,view_mem,limbs_view]
    rfl
  have dest : (BlsG1Compress.RISCV64.output t).base = (encoded (stack a)).base := land.actual.2
  rw [limbs_view,src,land.pointEq,dest] at value
  have call : Landing l msg (stack a) base .compress (clip (h.caller p site.placed)).cpu :=
    ⟨land.pc,land.sp,land.link,⟨land.actual.1,land.actual.2⟩,land.temp,
      land.key,land.message,land.signature,land.work,land.output⟩
  obtain ⟨f,pos,temp⟩ := Landing.compressed call r
  have back : Active l msg (stack a) u := ⟨f.stack,f.key,f.message,f.signature,f.work,f.output⟩
  exact ⟨n,u,y,step,h.next p value
    (land.compression_frame access (fun q nf no => frame q (not_or.mpr ⟨no,nf⟩))) ⟨back,pos,temp⟩,
    ⟨r.fixed 3 (by decide),r.fixed 4 (by decide)⟩⟩

theorem ToEncode.run_pair (h : ToEncode l msg base a s t) (j : ToEncode l msg base b u w)
    (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (left : EncodeSite base sc t) (right : EncodeSite base sc w) (sp : stack a = stack b)
    (ctx other : Ambient sc) (tick : Nat) (lft : Live sc m t x) (rgt : Live sc m' w x') :
    ∃ e n n' s₁ t₁ y y', List.length e ≤ BlsG1Compress.RISCV64.instructionBound ∧
      Segment ctx tick m x e n s₁ y ∧ Segment other tick m' x' e n' t₁ y' ∧
      AtCore l msg base a s₁ ∧ AtCore l msg base b t₁ ∧ Plain t s₁ ∧ Plain w t₁ := by
  have pair := h.same j sp
  obtain ⟨ev,f,_,_,_,_,_,_,eq,r,z⟩ := complete_pair
    (clip (h.caller p left.placed)) (clip (j.caller q right.placed)) ⟨pair.stack,pair.input,pair.output,pair.returnAddress⟩
  obtain ⟨_,_,_,first,a1,a2⟩ := h.resume p left r ctx tick lft
  obtain ⟨_,_,_,second,b1,b2⟩ := j.resume q right z other tick rgt
  rw [← eq] at second
  refine ⟨_,_,_,_,_,_,_,?_,first,second,a1,b1,a2,b2⟩
  rw [nativeEvents,List.length_map]
  exact r.bound

#print axioms ToEncode.resume
#print axioms ToEncode.run_pair

end Crypto.BlsFastVerify.RISCV64.Stages
