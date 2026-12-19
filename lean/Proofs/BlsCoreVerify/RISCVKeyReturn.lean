import Proofs.BlsCoreVerify.RISCVKeyImage
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)


open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsKeyValidatePoint.RISCV64 (scopeAt fullStack callerInput callerOutput)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point (savedAt)
variable {sc : BorrowScope} {ctx : Ambient sc} {i : Nat} {m n : Machine} {x y u v : CPU}
  {e : Trace} {log : Log} {top : Addr} {c : Context} {g : Grant l.hash c top}

open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsKeyValidatePoint.RISCV64 (Path)

theorem AtKey.verified (p : Entry l msg dst base a) (h : AtKey l msg base a s)
    (z : Live sc m s x) (img : ValidationImage (keyBase base) sc x)
    (run : Path (scopeAt (keyBase base) x) (nested ctx img.included i).schedule 0 m x e n y)
    (r : BlsKeyValidatePoint.RISCV64.Result (keyBase base) x y) :
    let u := keyAfter (scopeAt (keyBase base) x) s y
    KeyDecision l msg base a u ∧ BlsXmd.RISCV64.Plain s u ∧ (AccessReady base sc s → AccessReady base sc u) := by
  intro u
  have reg (j : Crypto.RISCV64.Reg) : x.reg j = s.reg j := by simp only [CPU.reg,z.agree.registers]
  have ret : ReturnedTo s u :=
    ⟨r.pc.trans (reg _),r.stack.trans (reg _),
      (r.saved (frameSlot 2) (by decide)).trans (reg _),
      (r.saved (frameSlot 3) (by decide)).trans (reg _),
      (r.saved (frameSlot 4) (by decide)).trans (reg _),
      (r.saved (frameSlot 5) (by decide)).trans (reg _),
      (r.saved (frameSlot 6) (by decide)).trans (reg _)⟩
  have same := h.input_key p z.agree img
  obtain ⟨_,sp,_,dest,_⟩ := h.inputs z.agree
  have output : callerOutput x = stagedKey l := by rw [callerOutput,dest];rfl
  have retained := key_retained img.included z.agree run.run
  refine ⟨h.arrived.judge p h.checked ret ⟨by change 2768 ≤ 3952;decide,retained,?_⟩ ?_ ?_,
    ⟨r.gp.trans (reg _),r.tp.trans (reg _)⟩,fun ready => ready.keep retained.perms⟩
  · intro ptr away out
    apply key_outside
    intro hit
    rcases hit with stk | slot
    · rw [fullStack,sp] at stk
      exact away stk
    · rw [output] at slot
      exact out slot
  · exact r.status.trans (congrArg BlsKeyValidatePoint.status same)
  · intro pt yes
    have value := r.point pt (by rw [same];exact yes)
    rw [dest] at value
    have eq : Unchanged y.mem u.mem (stagedKey l) := by
      intro ptr inside
      exact key_inside s y ptr (show (scopeAt (keyBase base) x).exclusive ptr from
        .inr (by rw [output];exact inside))
    exact (keep_g1 (p := l.q) p.inputs.space.layout.staged eq).trans value

theorem paired_key_public (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (pub : Same l a b) (h : AtKey l msg base a s) (k : AtKey l msg base b t)
    (z : BorrowAgreement sc.protected s x) (w : BorrowAgreement sc.protected t y)
    (left : ValidationImage (keyBase base) sc x) (right : ValidationImage (keyBase base) sc y) :
    BlsG1Uncompress.RISCV64.SamePublic x y := by
  obtain ⟨_,sp,src,out,link⟩ := h.inputs z
  obtain ⟨_,sp',src',out',link'⟩ := k.inputs w
  have eq : stack a = stack b := by simp only [stack,pub.sp]
  exact ⟨sp.trans ((congrArg Stack.child eq).trans sp'.symm),src.trans src'.symm,out.trans out'.symm,
    link.trans link'.symm,(h.input_key p z left).trans (pub.key.trans (k.input_key q w right).symm)⟩

#print axioms AtKey.verified
#print axioms paired_key_public

end Crypto.BlsCoreVerify.RISCV64.Stages
