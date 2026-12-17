import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Launch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region Address Authority)
open Crypto.BlsG1Uncompress.X86_64 (callerLink)
open Crypto.KzgValidateG1.X86_64 (ComputeChallengeImage scopeAt)

variable {s v u : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {c : CallSite} {k : Nat}
variable {auth : Authority} {adx : Bool}

structure AccessRights (b : Buffers) (stk : Region) (fixed : Region → Prop) (auth : Authority) : Prop where
  read : ∀ p, (ownership b stk fixed).protected p → X86.canonical p = true ∧ auth.readable p
  write : ∀ p, (ownership b stk fixed).exclusive p → X86.canonical p = true ∧ auth.writable p

structure ValidatorImage (fixed : Region → Prop) (base : Address) (adx : Bool) (auth : Authority) (s : Cpu) : Prop where
  image : ComputeChallengeImage adx base s auth
  covered : ∀ p, (scopeAt adx base s).shared p → ¬(Crypto.BlsG1Uncompress.X86_64.callerInput s).Contains p →
    ¬(callerLink s).Contains p → ∃ r, fixed r ∧ r.Contains p

theorem Launch.point (h : Launch s v u c base) (a : EntryData s b q fixed)
    (work : Working v b q k) (item : PointItem q)
    (input : v.regs.get .rdi = (item.input b).base)
    (dest : v.regs.get .rsi = b.point.base)
    (image : ValidatorImage fixed (c.target base) adx auth u)
    (rights : AccessRights b (stack s) fixed auth)
    (ret : canonical (c.link base) = true) :
    PointEntry b q item (stack s) fixed (c.target base) adx auth u := by
  have raw := ((h.stable a work.ready).transport work.ready work.payload).1
  refine ⟨work.ready,raw,h.pc,image.image,h.first.trans input,h.second.trans dest,
    h.frame.room,h.frame.align,?_,h.frame.inside 2568 (by decide),image.covered,
    h.live.trans work.live,h.frame.held,h.frame.link,h.frame.below 2568 (by decide),
    rights.read,rights.write⟩
  rw [h.link]
  exact ret

#print axioms Launch.point
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
