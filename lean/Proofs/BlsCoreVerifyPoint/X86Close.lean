import Proofs.BlsCoreVerifyPoint.X86Exit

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

theorem close_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast auth b)
    (h : AtExit l msg base a s) (j : AtExit l msg base b t)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 8 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (execute finish s) ∧ LinkedReplay (profileWrapperFamily fast base) auth t e (execute finish t) ∧
      Outcome l a (execute finish s) ∧ Outcome l b (execute finish t) := by
  have x := h.restore p
  have y := j.restore q
  have i := h.1.effect p
  have k := j.1.effect q
  have eq : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.1.regs.stack,j.1.regs.stack]
    simp only [stack,Stack.body,same]
  obtain ⟨e,left,right,n⟩ := Wrapper.profile_return_paired fast s t h.1.pc j.1.pc (p.image _ i)
    (q.image _ k) p.code q.code x.live y.live x.canonical y.canonical eq
    (Wrapper.return_grants _ _ x.live (by rw [h.1.regs.stack];exact p.restore))
    (Wrapper.return_grants _ _ y.live (by rw [j.1.regs.stack];exact q.restore))
  exact ⟨e,n,left,right,h.outcome p x,j.outcome q y⟩

#print axioms close_pair

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
