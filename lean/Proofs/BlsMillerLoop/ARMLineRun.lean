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

theorem line_run (a : Active base b k s) (d : Active base b k t)
    (g : Calls base b k s) (j : Calls base b k t)
    (h : FieldData base b k m s) (l : FieldData base b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.pc = base + BitVec.ofNat 64 (lineSite add).beginAt)
    (pos' : t.pc = base + BitVec.ofNat 64 (lineSite add).beginAt)
    (len : left.length + (right.length+1) = b.count)
    (hs : Pending b (memory s) add left right r f) (ht : Pending b (memory t) add left right r f) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ BlsFp12MulLineStandard.ARM64.instructionBound ∧
      Path base s ((lineSite add).trace s) ((lineSite add).child base s) ∧
      Path base t ((lineSite add).trace s) ((lineSite add).child base t) ∧
      Path base ((lineSite add).child base s) es u ∧ Path base ((lineSite add).child base t) es w ∧
      Launched base b k (lineSite add) s ∧ Launched base b k (lineSite add) t ∧
      MultiplyArgs b ((lineSite add).child base s) ∧ MultiplyArgs b ((lineSite add).child base t) ∧
      Pending b (memory ((lineSite add).child base s)) add left right r f ∧ Pending b (memory ((lineSite add).child base t)) add left right r f ∧
      FieldResult b k ((lineSite add).child base s) u false ∧ FieldResult b k ((lineSite add).child base t) w false := by
  obtain ⟨x,p,leftVal⟩ := a.lineCall g pa pos len hs
  obtain ⟨y,q,rightVal⟩ := d.lineCall j pd pos' len ht
  obtain ⟨link,rightPath⟩ := x.communication y a d pos pos'
  have entryL : ((lineSite add).child base s).pc = lineBase base := by cases add <;> rfl
  have entryR : ((lineSite add).child base t).pc = lineBase base := by cases add <;> rfl
  obtain ⟨c,ec⟩ := (x.fields h).lineEntry x.ready p entryL leftVal
  have second : ∃ c : BlsFp12MulLineStandard.ARM64.Invocation (lineBase base), c.cpu = ((lineSite add).child base t) := by

    exact (y.fields l).lineEntry y.ready q entryR rightVal
  obtain ⟨e,ee⟩ := second
  have room : 1744 ≤ k.depth := by have := h.room;omega
  obtain ⟨u,w,events,limit,r1,r2,res1,res2⟩ :=
    p.paired q a.access.frame a.fits room
      x.ready.top y.ready.top link c e ec ee
  exact ⟨u,w,events,limit,x.path,rightPath,r1,r2,x,y,p,q,leftVal,rightVal,res1,res2⟩

#print axioms line_run

end Crypto.BlsMillerLoop.ARM64
