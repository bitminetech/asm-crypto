import Proofs.BlsG2InSubgroup.X86Complete
import Proofs.BlsCoreVerifyPoint.X86GroupSite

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

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.X86_64 (loc slot flagRegion usage entrySaved childLink activeStack)

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsG2Mul.Standard.X86_64 (CanRead)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2InSubgroup (Site)
open Crypto.BlsG2InSubgroup.X86_64 (Resources scopeAt target atIndex instructions entryLink link image subgroupStatic Tables)

open Crypto.BlsG2InSubgroup.X86_64 (Same Complete native_pair stepsBound inputPoint Walk)
open Crypto.BlsG2InSubgroup (test bit)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

structure GroupAnswer (s t : Cpu) : Prop where
  returned : ReturnedTo s t
  reply : (memory t).read64 (s.regs.get .rsi) =
    bit (BlsG2InSubgroup.test (BlsG2Double.decode (BlsG2Double.readPoint (memory s) (s.regs.get .rdi))))

structure GroupRun (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  run : letI : FeatureProfile := ⟨fast⟩
        Walk base auth (scopeAt base s) s e t
  frame : letI : FeatureProfile := ⟨fast⟩
          ∀ p, ¬(scopeAt base s).exclusive p → t.mem.read p = s.mem.read p

def groupBound (fast : Bool) : Nat := @stepsBound ⟨fast⟩

theorem group_native (fast : Bool) :
    letI : FeatureProfile := ⟨fast⟩
    ∀ (c d : Resources base), Same c.cpu d.cpu →
    ∃ e u v, e.length ≤ groupBound fast ∧ GroupRun fast base c.authority c.cpu e u ∧
      GroupRun fast base d.authority d.cpu e v ∧ GroupAnswer c.cpu u ∧ GroupAnswer d.cpu v := by
  letI : FeatureProfile := ⟨fast⟩
  intro c d same
  obtain ⟨_,_,_,n,l,r⟩ := native_pair (c := c) (d := d) same
  exact ⟨_,_,_,n,⟨l.path,l.frame⟩,⟨r.path,r.frame⟩,
    ⟨⟨l.pc,l.stack,l.saved 0,l.saved 1,l.saved 2,l.saved 3,l.saved 4,l.live⟩,l.value⟩,
    ⟨⟨r.pc,r.stack,r.saved 0,r.saved 1,r.saved 2,r.saved 3,r.saved 4,r.live⟩,r.value⟩⟩

#print axioms group_native

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
