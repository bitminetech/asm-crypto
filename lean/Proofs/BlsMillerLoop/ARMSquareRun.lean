import Proofs.BlsMillerLoop.ARMFieldCall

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

theorem square_run (a : Active base b k s) (d : Active base b k t)
    (g : Calls base b k s) (j : Calls base b k t)
    (h : FieldData base b k m s) (l : FieldData base b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.pc = base + BitVec.ofNat 64 Site.square.beginAt)
    (pos' : t.pc = base + BitVec.ofNat 64 Site.square.beginAt)
    (hs : Holds b (memory s) v) (ht : Holds b (memory t) v) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ BlsFp12Square.ARM64.instructionBound ∧
      Path base s (Site.square.trace s) (Site.square.child base s) ∧
      Path base t (Site.square.trace s) (Site.square.child base t) ∧
      Path base (Site.square.child base s) es u ∧ Path base (Site.square.child base t) es w ∧
      Launched base b k Site.square s ∧ Launched base b k Site.square t ∧
      SquareArgs b (Site.square.child base s) ∧ SquareArgs b (Site.square.child base t) ∧
      Holds b (memory (Site.square.child base s)) v ∧ Holds b (memory (Site.square.child base t)) v ∧
      FieldResult b k (Site.square.child base s) u true ∧ FieldResult b k (Site.square.child base t) w true := by
  obtain ⟨x,p,leftVal⟩ := a.squareCall g pa pos hs
  obtain ⟨y,q,rightVal⟩ := d.squareCall j pd pos' ht
  obtain ⟨link,rightPath⟩ := x.communication y a d pos pos'
  have entryL : (Site.square.child base s).pc = squareBase base := by rfl
  have entryR : (Site.square.child base t).pc = squareBase base := by rfl
  obtain ⟨c,ec⟩ := (x.fields h).squareEntry x.ready p entryL leftVal.acc
  have second : ∃ c : BlsFp12Square.ARM64.Invocation (squareBase base), c.cpu = (Site.square.child base t) := by

    exact (y.fields l).squareEntry y.ready q entryR rightVal.acc
  obtain ⟨e,ee⟩ := second
  have room : 2416 ≤ k.depth := h.room
  obtain ⟨u,w,events,limit,r1,r2,res1,res2⟩ :=
    p.paired q a.access.frame a.fits room
      x.ready.top y.ready.top link c e ec ee
  exact ⟨u,w,events,limit,x.path,rightPath,r1,r2,x,y,p,q,leftVal,rightVal,res1,res2⟩

#print axioms square_run

end Crypto.BlsMillerLoop.ARM64
