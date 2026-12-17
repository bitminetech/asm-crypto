import Proofs.KzgProofImpl.ARMCapacity
import Proofs.KzgProofImpl.ARMDomainArgs
import Proofs.KzgProofImpl.ARMHitArgs
import Proofs.KzgProofImpl.ARMLinearArgs
import Proofs.KzgProofImpl.ARMLoops
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline (Address)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

open Crypto.Kzg.ProofImpl.Image
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
inductive Edge
  | evaluate | domain | hit | linear
  deriving DecidableEq

namespace Edge
def site : Edge → Nat
  | .evaluate => 76
  | .domain => 84
  | .hit => 248
  | .linear => 352

def delta : Edge → Int
  | .evaluate => arm64EvaluateDelta
  | .domain => arm64DomainDelta
  | .hit => arm64QuotientDelta
  | .linear => arm64LincombDelta

def receiver (base : Address) (c : Edge) := base + BitVec.ofInt 64 (delta c)
def link (base : Address) (c : Edge) := base + BitVec.ofNat 64 (site c + 4)

def entered (c : Edge) (u : State) := execute (callAt (site c) (delta c)) u

theorem transfer (base : Address) (c : Edge) (u : State)
    (pc : u.pc = base + BitVec.ofNat 64 (site c)) :
    let t := entered c u
    t.pc = receiver base c ∧ t.readReg64 .lr = link base c ∧ t.sp = u.sp ∧ t.mem = u.mem ∧
    t.status = u.status ∧ ∀ i : BitVec 5, i ≠ 30#5 → t.regs.regs i = u.regs.regs i := by
  have target : u.pc + BitVec.ofInt 64 (delta c - site c) = receiver base c := by
    rw [pc,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add,← add_sub_assoc,add_sub_cancel_left]
    rfl
  simp only [entered,callAt,Crypto.Poly1305.ARM64.call_state,target,link]
  refine ⟨rfl,?_,rfl,rfl,rfl,?_⟩
  · simp [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,pc,
      BitVec.add_assoc,BitVec.ofNat_add]
  · intro i ne
    simp [State.setPC,State.writeReg64,RegFile.write,ne]


def events (k : Edge) (s : State) := [instructionObservation (callAt (site k) (delta k)) s]

theorem path {c : Context} {s : State} (k : Edge) (h : Ready c s)
    (pc : s.pc = c.base + BitVec.ofNat 64 (site k)) (live : s.status = .Running) :
    c.Path s (events k s) (entered k s) := by
  apply jump _ (.call _) pc (by cases k <;> decide) h.code live
    ((transfer c.base k s pc).2.2.2.2.1.trans live)
  cases k with
  | evaluate => exact fragments.evaluateCallOK
  | domain => exact fragments.domainCallOK
  | hit => exact fragments.hitCallOK
  | linear => exact fragments.linearCallOK

theorem events_eq {s t : State} (k : Edge) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    events k s = events k t := by
  simp [events,callAt,instructionObservation,dataAccesses,execInstWithSvc,State.setPC,State.writeReg64,pc,sp]

end Edge

end Crypto.Kzg.ProofImpl.ARM64
