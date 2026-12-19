import Proofs.BlsMillerLoop.RISCVFieldData

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem Launched.fields (l : Launched start b k site s) (h : FieldData start b k m s) :
    FieldData start b k m (site.child start.pc s) :=
  h.after l.path (l.dispatch.impact l.ready.fits).outside

theorem Launched.communication {other : CPU}
    (_l : Launched start b k site s) (d : Launched other b k site t)
    (_h : Active start b k s) (_g : Active other b k t)
    (pos : s.pc = start.pc + BitVec.ofNat 64 site.beginAt)
    (pos' : t.pc = other.pc + BitVec.ofNat 64 site.beginAt) (same : start.pc = other.pc) :
    (site.child start.pc s).reg 1 = (site.child other.pc t).reg 1 ∧
    Path other t (site.trace s) (site.child other.pc t) := by
  have pc : s.pc = t.pc := by rw [pos,pos',same]
  have obs := site.public pc
  constructor
  · rw [site.link,site.link,same]
  · rw [obs]
    exact d.path

theorem Launched.rejoin (l : Launched start b k site s)
    (h : Active start b k s) (res : Returned (site.child start.pc s) t)
    (path : Path start (site.child start.pc s) es t)
    (frame : Impact b k (memory (site.child start.pc s)) (memory t)) :
    Active start b k t ∧ Carried s t ∧ Impact b k (memory s) (memory t) ∧
    t.pc = site.linkValue start.pc := by
  have result := (l.dispatch.impact h.fits).trans frame
  obtain ⟨regs,pc,sp⟩ := site.resume_at l.args res
  exact ⟨h.advance (l.path.append path) sp,regs,result,pc⟩

theorem Active.squareCall (h : Active start b k s) (g : Calls start b k s)
    (a : Pointers b s) (pos : s.pc = start.pc + BitVec.ofNat 64 Site.square.beginAt)
    (state : Holds b (memory s) v) :
    Launched start b k .square s ∧ SquareArgs b (Site.square.child start.pc s) ∧
    Holds b (memory (Site.square.child start.pc s)) v := by
  obtain ⟨p,u,w⟩ := prepare_square a
  have launched := h.launch g .square pos p
  exact ⟨launched,SquareArgs.called start.pc Site.square.offset Site.square.delta
    (t := execute squareArgs s) ⟨u,w⟩,launched.dispatch.holds h.fits h.access.frame state⟩

def lineSite (add : Bool) := if add then Site.addLine else Site.doubleLine

theorem Active.lineCall (h : Active start b k s) (g : Calls start b k s)
    (a : Pointers b s) (pos : s.pc = start.pc + BitVec.ofNat 64 (lineSite add).beginAt)
    (len : left.length + (right.length+1) = b.count)
    (state : Pending b (memory s) add left right r f) :
    Launched start b k (lineSite add) s ∧ MultiplyArgs b ((lineSite add).child start.pc s) ∧
    Pending b (memory ((lineSite add).child start.pc s)) add left right r f := by
  obtain ⟨p,u,w,z⟩ := prepare_multiply a
  cases add
  all_goals
    have launched := h.launch g _ pos (by exact p)
    exact ⟨launched,MultiplyArgs.called start.pc _ _ (t := execute mulArgs s) ⟨u,w,z⟩,
      launched.dispatch.pending h.fits h.access.frame len state⟩

#print axioms Launched.fields
#print axioms Launched.communication
#print axioms Launched.rejoin
#print axioms Active.squareCall
#print axioms Active.lineCall

end Crypto.BlsMillerLoop.RISCV64
