import Proofs.BlsMillerLoop.ARMFieldData

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem Launched.fields (l : Launched base b k site s) (h : FieldData base b k m s) :
    FieldData base b k m (site.child base s) :=
  h.after l.path (l.dispatch.impact l.ready.fits).outside

theorem Launched.communication
    (_l : Launched base b k site s) (d : Launched base b k site t)
    (h : Active base b k s) (g : Active base b k t)
    (pos : s.pc = base + BitVec.ofNat 64 site.beginAt)
    (pos' : t.pc = base + BitVec.ofNat 64 site.beginAt) :
    (site.child base s).readReg64 .lr = (site.child base t).readReg64 .lr ∧
    Path base t (site.trace s) (site.child base t) := by
  have pc : s.pc = t.pc := by rw [pos,pos']
  have obs := site.public pc (h.top.trans g.top.symm)
  constructor
  · rw [site.link,site.link]
  · rw [obs]
    exact d.path

theorem Launched.rejoin (l : Launched base b k site s)
    (h : Active base b k s) (res : Returned (site.child base s) t)
    (path : Path base (site.child base s) es t)
    (frame : Impact b k (memory (site.child base s)) (memory t)) :
    Active base b k t ∧ Carried s t ∧ Impact b k (memory s) (memory t) ∧
    t.pc = site.linkValue base := by
  have result := (l.dispatch.impact h.fits).trans frame
  obtain ⟨regs,pc,sp⟩ := site.resume_at l.args res
  exact ⟨h.advance (l.path.append path) sp res.live,regs,result,pc⟩

theorem Active.squareCall (h : Active base b k s) (g : Calls base b k s)
    (a : Pointers b s) (pos : s.pc = base + BitVec.ofNat 64 Site.square.beginAt)
    (state : Holds b (memory s) v) :
    Launched base b k .square s ∧ SquareArgs b (Site.square.child base s) ∧
    Holds b (memory (Site.square.child base s)) v := by
  obtain ⟨p,u,w⟩ := prepare_square a
  have launched := h.launch g .square pos p
  exact ⟨launched,SquareArgs.called base Site.square.offset Site.square.delta
    (t := runDecoded squareArgs s) ⟨u,w⟩,launched.dispatch.holds h.fits h.access.frame state⟩

def lineSite (add : Bool) := if add then Site.addLine else Site.doubleLine

theorem Active.lineCall (h : Active base b k s) (g : Calls base b k s)
    (a : Pointers b s) (pos : s.pc = base + BitVec.ofNat 64 (lineSite add).beginAt)
    (len : left.length + (right.length+1) = b.count)
    (state : Pending b (memory s) add left right r f) :
    Launched base b k (lineSite add) s ∧ MultiplyArgs b ((lineSite add).child base s) ∧
    Pending b (memory ((lineSite add).child base s)) add left right r f := by
  obtain ⟨p,u,w,z⟩ := prepare_multiply a
  cases add
  all_goals
    have launched := h.launch g _ pos (by exact p)
    exact ⟨launched,MultiplyArgs.called base _ _ (t := runDecoded mulArgs s) ⟨u,w,z⟩,
      launched.dispatch.pending h.fits h.access.frame len state⟩

#print axioms Launched.fields
#print axioms Launched.communication
#print axioms Launched.rejoin
#print axioms Active.squareCall
#print axioms Active.lineCall

end Crypto.BlsMillerLoop.ARM64
