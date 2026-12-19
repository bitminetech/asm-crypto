import Proofs.BlsMillerLoop.X86FieldData

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem Launched.fields (l : Launched start auth b k site s) (h : FieldData start auth b k m s) :
    FieldData start auth b k m (site.child start.rip s) :=
  h.after l.path (l.dispatch.impact l.ready.fits).outside

theorem Launched.communication {other : Cpu} {auth' : Authority}
    (_l : Launched start auth b k site s) (d : Launched other auth' b k site t)
    (h : Active start auth b k s) (g : Active other auth' b k t)
    (pos : s.rip = start.rip + BitVec.ofNat 64 site.beginAt)
    (pos' : t.rip = other.rip + BitVec.ofNat 64 site.beginAt) (same : start.rip = other.rip) :
    (site.child start.rip s).mem.readSize .q ((site.child start.rip s).regs.get .rsp) = (site.child other.rip t).mem.readSize .q ((site.child other.rip t).regs.get .rsp) ∧
    Path other auth' t (site.trace start.rip s) (site.child other.rip t) := by
  have pc : s.rip = t.rip := by rw [pos,pos',same]
  have obs := site.public start.rip pc (h.top.trans g.top.symm) h.live g.live
  constructor
  · rw [site.link,site.link,same]
  · rw [obs,same]
    exact d.path

theorem Launched.rejoin (l : Launched start auth b k site s)
    (h : Active start auth b k s) (res : Returned (site.child start.rip s) t)
    (path : Path start auth (site.child start.rip s) es t)
    (frame : Impact b k (memory (site.child start.rip s)) (memory t)) :
    Active start auth b k t ∧ Carried s t ∧ Impact b k (memory s) (memory t) ∧
    t.rip = site.linkValue start.rip := by
  have result := (l.dispatch.impact h.fits).trans frame
  obtain ⟨regs,pc,sp⟩ := site.resume_at l.args res
  exact ⟨h.advance (l.path.append path) sp res.live result.outside,regs,result,pc⟩

theorem Active.squareCall (h : Active start auth b k s) (g : Calls start auth b k s)
    (a : Pointers b s) (pos : s.rip = start.rip + BitVec.ofNat 64 Site.square.beginAt)
    (state : Holds b (memory s) v) :
    Launched start auth b k .square s ∧ SquareArgs b (Site.square.child start.rip s) ∧
    Holds b (memory (Site.square.child start.rip s)) v := by
  obtain ⟨p,u,w⟩ := prepare_square a h.live
  have launched := h.launch g .square pos p
  exact ⟨launched,SquareArgs.called start.rip Site.square.offset Site.square.delta
    (t := execute squareArgs s) ⟨u,w⟩,launched.dispatch.holds h.fits h.access.frame state⟩

def lineSite (add : Bool) := if add then Site.addLine else Site.doubleLine

theorem Active.lineCall (h : Active start auth b k s) (g : Calls start auth b k s)
    (a : Pointers b s) (pos : s.rip = start.rip + BitVec.ofNat 64 (lineSite add).beginAt)
    (len : left.length + (right.length+1) = b.count)
    (state : Pending b (memory s) add left right r f) :
    Launched start auth b k (lineSite add) s ∧ MultiplyArgs b ((lineSite add).child start.rip s) ∧
    Pending b (memory ((lineSite add).child start.rip s)) add left right r f := by
  obtain ⟨p,u,w,z⟩ := prepare_multiply a h.live
  cases add
  all_goals
    have launched := h.launch g _ pos (by exact p)
    exact ⟨launched,MultiplyArgs.called start.rip _ _ (t := execute mulArgs s) ⟨u,w,z⟩,
      launched.dispatch.pending h.fits h.access.frame len state⟩

#print axioms Launched.fields
#print axioms Launched.communication
#print axioms Launched.rejoin
#print axioms Active.squareCall
#print axioms Active.lineCall

end Crypto.BlsMillerLoop.X86_64
