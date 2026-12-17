import Proofs.KzgProofImpl.X86Capacity
import Proofs.KzgProofImpl.X86DomainArgs
import Proofs.KzgProofImpl.X86HitArgs
import Proofs.KzgProofImpl.X86LinearArgs
import Proofs.KzgProofImpl.X86Loops
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline (Address)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect)

open Crypto.Kzg.ProofImpl.Image
open Crypto.Baseline (Region)
open Crypto.X86_64 (Event byteView byteView_read64 read64_write64)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
inductive Edge
  | evaluate | domain | hit | linear
  deriving DecidableEq

namespace Edge
def site : Edge → Nat
  | .evaluate => 55
  | .domain => 63
  | .hit => 283
  | .linear => 413

def delta (adx : Bool) : Edge → Int
  | .evaluate => evaluateDelta adx
  | .domain => domainDelta adx
  | .hit => quotientDelta adx
  | .linear => lincombDelta adx

def receiver (adx : Bool) (base : Address) (c : Edge) := base + BitVec.ofInt 64 (delta adx c)
def link (base : Address) (c : Edge) := base + BitVec.ofNat 64 (site c + 5)

def entered (adx : Bool) (base : Address) (c : Edge) (u : Cpu) := called base (site c) (delta adx c) u

theorem transfer (adx : Bool) (base : Address) (c : Edge) (u : Cpu) :
    let t := entered adx base c u
    t.rip = receiver adx base c ∧ t.regs.get .rsp = u.regs.get .rsp - 8#64 ∧
    t.mem = u.mem.writeSize .q (u.regs.get .rsp - 8#64) (link base c) ∧ t.ms = u.ms ∧
    ∀ i, i ≠ .rsp → t.regs.get i = u.regs.get i := by
  simp [entered,called,link,receiver,Regs.get_set_same]
  intro i hi
  exact Regs.get_set_ne _ _ _ _ (Ne.symm hi)


def events (adx : Bool) (k : Edge) (s : Cpu) : List Event :=
  [(s.rip,callAt (site k) (delta adx k),[⟨true,s.regs.get .rsp-8#64,8⟩])]

theorem path {c : Context} {s : Cpu} (k : Edge) (h : Ready c s)
    (pc : s.rip = c.base + BitVec.ofNat 64 (site k)) (live : s.ms = none)
    (sp : s.regs.get .rsp = c.frame.low) (target : canonical (receiver c.adx c.base k) = true) :
    c.Path s (events c.adx k s) (entered c.adx c.base k s) := by
  refine Walk.main (child_call_replay s (site k) (delta c.adx k) pc live target h.code h.rights
    ?_ (by cases c.adx <;> cases k <;> decide +kernel) (by cases k <;> decide) ?_)
  · cases k with
    | evaluate => exact (fragments _).evaluateCallOK
    | domain => exact (fragments _).domainCallOK
    | hit => exact (fragments _).hitCallOK
    | linear => exact (fragments _).linearCallOK
  · rw [sp]
    rintro _ ⟨j,hj,rfl⟩
    have a := h.layout.good.link (by change 8 ≤ 1488;decide)
    exact h.write _ (.inl (h.layout.child _ (a.inside _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ a.valid j hj))))

theorem events_eq {s t : Cpu} (adx : Bool) (k : Edge) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : events adx k s = events adx k t := by
  rw [events,events,pc,sp]

end Edge

end Crypto.Kzg.ProofImpl.X86_64
