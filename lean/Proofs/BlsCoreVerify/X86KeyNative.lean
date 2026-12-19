import Proofs.BlsCoreVerify.X86KeySite
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsKeyValidatePoint.X86_64 (callerAuthority)

open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
open Crypto.BlsKeyValidatePoint.X86_64 (workStack fullStack)
open Crypto.BlsG1Uncompress.X86_64 (callerOutput)

structure KeyRun (fast : Bool) (addr : Val) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  run : LinkedReplay (BlsKeyValidatePoint.X86_64.family fast addr) (callerAuthority fast addr s auth) s e t
  platform : Crypto.X86_64.platformState t = Crypto.X86_64.platformState s

theorem Arrived.verified (p : Entry l msg dst base fast auth a) (h : Arrived l msg fast base a s .validate)
    (ok : Checked l (wire l (memory a)) (memory s)) {e}
    (run : KeyRun fast (keyBase base) auth s e t) (r : BlsKeyValidatePoint.X86_64.Result s t) :
    KeyDecision l msg base a t := by
  have z := r.abi
  have ret : ReturnedTo s t := ⟨z.returnPC,z.stack,z.saved 0,z.saved 1,z.saved 2,z.saved 3,z.saved 4,z.live⟩
  refine h.judge p ok ret ⟨by change 2504 ≤ 3688;decide,byte_retained _ _,?_⟩ ?_ ?_
  · intro ptr free away
    change some (none,t.mem.read ptr) = some (none,s.mem.read ptr)
    rw [run.run.keeps_unwritable ptr]
    intro w
    rcases w.2 with hit | hit
    · rw [workStack,fullStack,h.landing.sp] at hit
      exact free hit
    · rw [callerOutput,h.landing.actual.2] at hit
      exact away hit
  · rw [r.status,h.key_bytes p]
  · intro pt yes
    have val := r.success pt (by rw [h.key_bytes p];exact yes)
    change BlsG1Double.readPoint (memory t) (s.regs.get .rsi) = pt at val
    rw [h.landing.actual.2] at val
    exact val

theorem Entry.validate (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (hs : Progress l msg base a s CallSite.validate.start) (ht : Progress l msg base b t CallSite.validate.start)
    (ok : Checked l (wire l (memory a)) (memory s)) (ok' : Checked l (wire l (memory b)) (memory t))
    (left : KeySite fast (keyBase base) auth (entered fast .validate s)) (rightSite : KeySite fast (keyBase base) right (entered fast .validate t))
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) (key : publicKey l (memory a) = publicKey l (memory b)) :
    ∃ front body back sa sb u v, List.length front ≤ 6 ∧
      List.length body ≤ Crypto.BlsKeyValidatePoint.X86_64.instructionBound fast ∧ List.length back ≤ 2 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s front (entered fast .validate s) ∧ LinkedReplay (profileWrapperFamily fast base) right t front (entered fast .validate t) ∧
      KeyRun fast (keyBase base) auth (entered fast .validate s) body sa ∧
      KeyRun fast (keyBase base) right (entered fast .validate t) body sb ∧
      LinkedReplay (profileWrapperFamily fast base) auth sa back u ∧ LinkedReplay (profileWrapperFamily fast base) right sb back v ∧
      AfterKey l msg base a u (keyAccepted l a) ∧ AfterKey l msg base b v (keyAccepted l a) := by
  obtain ⟨front,n,i,j⟩ := hs.jump_pair p q .validate ht same
  obtain ⟨x,aok⟩ := arrive_key p hs ok
  obtain ⟨y,bok⟩ := arrive_key q ht ok'
  have pub := key_public p q x y same key
  obtain ⟨body,sa,sb,lft,rgt,m,r1,r2⟩ := Crypto.BlsKeyValidatePoint.X86_64.paired_serial
    (x.key_call p left) (y.key_call q rightSite) pub

  have one : KeyRun fast (keyBase base) auth (entered fast .validate s) body sa := ⟨lft,r1.preservedPlatform⟩
  have two : KeyRun fast (keyBase base) right (entered fast .validate t) body sb := ⟨rgt,r2.preservedPlatform⟩
  have g := x.verified p aok one r1
  have h := y.verified q bok two r2
  obtain ⟨back,u,v,k,r,w,lok,rok⟩ := key_routes p q g h key
  exact ⟨front,body,back,sa,sb,u,v,n,m,k,i,j,one,two,r,w,lok,rok⟩

#print axioms Arrived.verified
#print axioms Entry.validate

end Crypto.BlsCoreVerify.X86_64.Stages
