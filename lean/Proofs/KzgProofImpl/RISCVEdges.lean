import Proofs.KzgProofImpl.RISCVCapacity
import Proofs.KzgProofImpl.RISCVDomainArgs
import Proofs.KzgProofImpl.RISCVHitArgs
import Proofs.KzgProofImpl.RISCVLinearArgs
import Proofs.KzgProofImpl.RISCVLoops
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline (Address)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute Op)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall call_effect)

open Crypto.Kzg.ProofImpl.Image
open Crypto.Baseline (Region)
open Crypto.RISCV64 (Access)
open Crypto.RISCV64.Linked (fragment_replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (observations)
inductive Edge
  | evaluate | domain | hit | linear
  deriving DecidableEq

namespace Edge
def site : Edge → Nat
  | .evaluate => 60
  | .domain => 66
  | .hit => 226
  | .linear => 326

def delta : Edge → Int
  | .evaluate => riscvEvaluateDelta
  | .domain => riscvDomainDelta
  | .hit => riscvQuotientDelta
  | .linear => riscvLincombDelta

def receiver (base : Address) (c : Edge) := base + BitVec.ofInt 64 (delta c)
def link (base : Address) (c : Edge) := base + BitVec.ofNat 64 (site c + 4)

def entered (c : Edge) (u : CPU) := execute [linkedCall (delta c) (site c)] u

theorem transfer (base : Address) (c : Edge) (u : CPU)
    (pc : u.pc = base + BitVec.ofNat 64 (site c)) :
    let t := entered c u
    t.pc = receiver base c ∧ t.reg 1#5 = link base c ∧ t.mem = u.mem ∧
    ∀ i : BitVec 5, i ≠ 1#5 → t.reg i = u.reg i := by
  have h := call_effect u base (delta c) (site c) pc
  refine ⟨h.1,h.2.1,h.2.2.2.2.2.2,?_⟩
  intro i ne
  have distinct : 1 ≠ i.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq.symm)
  simp [entered,linkedCall,execute,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,CPU.put,CPU.advance,CPU.reg,Vector.getElem_set,distinct]


def events (k : Edge) (s : CPU) := observations [linkedCall (delta k) (site k)] s

theorem path {c : Context} {s : CPU} (k : Edge) (h : Ready c s)
    (pc : s.pc = c.base + BitVec.ofNat 64 (site k)) :
    c.Path s (events k s) (entered k s) := by
  refine embed_main (fragment_replay (fragment c.entry (site k) [linkedCall (delta k) (site k)] ?_)
    pc h.main h.exec ⟨rfl,trivial⟩)
  cases k with
  | evaluate => rw [show [linkedCall (delta .evaluate) (site .evaluate)] = evaluateCall from evaluateCall_bytes.symm]; exact fragments.evaluateCallOK
  | domain => rw [show [linkedCall (delta .domain) (site .domain)] = domainCall from domainCall_bytes.symm]; exact fragments.domainCallOK
  | hit => rw [show [linkedCall (delta .hit) (site .hit)] = hitCall from hitCall_bytes.symm]; exact fragments.hitCallOK
  | linear => rw [show [linkedCall (delta .linear) (site .linear)] = linearCall from linearCall_bytes.symm]; exact fragments.linearCallOK

theorem events_eq {s t : CPU} (k : Edge) (pc : s.pc = t.pc) : events k s = events k t := by
  change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
  rw [pc]

end Edge

end Crypto.Kzg.ProofImpl.RISCV64
