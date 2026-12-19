import Proofs.BlsCoreVerifyPoint.X86NegSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsSkToPk.X86_64 (WordGrants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsG1Neg.X86Profiles
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

open Crypto.Kzg.G1Fft.X86_64.Session.Neg (Route Serial restrict cost)
variable {e : List Event} {i : Crypto.BlsG1Neg.X86Profiles.Caller fast base}

def NegRun (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) :=
  ∃ r : Crypto.BlsG1Neg.X86Profiles.Caller fast base, r.cpu = s ∧ r.authority = auth ∧ Route r e t

structure NegAnswer (s t : Cpu) : Prop where
  returned : ReturnedTo s t
  access : Retained (memory s) (memory t)
  value : BlsG1Neg.Result (readPoint (memory s) (s.regs.get .rdi)) (readPoint (memory t) (s.regs.get .rsi))
  outside : ∀ p, ¬(frameRegion s).Contains p → ¬(wholePoint (s.regs.get .rsi)).Contains p →
    (memory t).cells p = (memory s).cells p

theorem neg_access (_h : Route i e t) : Retained (memory i.cpu) (memory t) := by
  exact byte_retained _ _

theorem neg_answer (h : Serial i e t) : NegAnswer i.cpu t := by
  have k := h.kept
  refine ⟨⟨k.pc,k.stack,k.vals,k.count,k.roots,k.index,k.depth,k.live⟩,
    neg_access h.path,h.value,h.outside⟩

theorem neg_native (left rightSite : Crypto.BlsG1Neg.X86Profiles.Caller fast base)
    (pub : Crypto.BlsG1Neg.X86Profiles.SamePublic (restrict left) (restrict rightSite)) :
    ∃ e u v, List.length e ≤ cost ∧ NegRun fast base left.authority left.cpu e u ∧
      NegRun fast base rightSite.authority rightSite.cpu e v ∧
      NegAnswer left.cpu u ∧ NegAnswer rightSite.cpu v := by
  obtain ⟨u,e,lrun⟩ := Crypto.Kzg.G1Fft.X86_64.Session.Neg.run left
  obtain ⟨v,f,rrun⟩ := Crypto.Kzg.G1Fft.X86_64.Session.Neg.run rightSite
  have same := lrun.path.public rrun.path pub
  subst f
  exact ⟨_,u,v,lrun.path.length,⟨left,rfl,rfl,lrun.path⟩,⟨rightSite,rfl,rfl,rrun.path⟩,
    neg_answer lrun,neg_answer rrun⟩

#print axioms neg_access
#print axioms neg_answer
#print axioms neg_native

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
