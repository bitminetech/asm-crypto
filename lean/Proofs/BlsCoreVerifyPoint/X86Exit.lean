import Proofs.BlsCoreVerifyPoint.X86Release
import Proofs.BlsCoreVerifyPoint.X86ParseRoute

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


theorem AtExit.restore (p : Entry l msg dst base fast auth a) (h : AtExit l msg base a s) : Exit a s := by
  refine ⟨spill_valid p.inputs.space,h.1.regs.stack,spill_kept p.inputs.space p.capture h.1.trail,
    h.1.regs.live,?_,p.link.target⟩
  have kept := (h.1.effect p).keep (r := linkSlot a)
    ⟨p.link.valid,p.link.stackAway,p.link.work,p.link.out⟩
  have v := BlsPairingCheck.keep_word kept p.link.valid
  unfold memory at v
  rw [← Crypto.X86_64.byteView_read64,← Crypto.X86_64.byteView_read64] at v
  exact v

structure Outcome (l : Layout) (a s : Cpu) : Prop where
  abi : BlsXmd.X86_64.Returned a s
  result : Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  effect : Effect l (stack a) (memory a) (memory s)

theorem AtExit.outcome (p : Entry l msg dst base fast auth a) (h : AtExit l msg base a s)
    (z : Exit a s) : Outcome l a (execute finish s) := by
  have eq : memory (execute finish s) = memory s := by
    unfold memory
    rw [(return_effect s z.live z.canonical).2.2.2.1]
  exact ⟨z.abi,by rw [eq];exact h.2,by rw [eq];exact h.1.effect p⟩

#print axioms AtExit.restore
#print axioms AtExit.outcome

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
