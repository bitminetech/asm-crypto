import Proofs.BlsMillerLoop.ARMSeedPair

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
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}

attribute [local irreducible] rowStage seedStep Sweep.advance oneStage

structure Initialized (base : Word) (b : Buffers) (k : Stack) (xs : List Pair) (s : Arm64.State) : Prop where
  active : Active base b k s
  value : Holds b (memory s) (BlsMillerLoop.start xs)
  pos : s.pc = base + BitVec.ofNat 64 (seedEnd true)

theorem Seeding.finish (r : Seeding base b k xs b.count s) :
    let u := oneStage true s
    Path base s (oneEvents true s) u ∧ Initialized base b k xs u ∧
    InPass s u ∧ PassFrame b k (memory s) (memory u) ∧ LimbProgress true s := by
  have h := r.active
  have pos : s.pc = base + BitVec.ofNat 64 (oneSite true) := by
    rw [r.pos,if_neg (Nat.lt_irrefl _)]
    rfl
  obtain ⟨first,progress,g,impact,value⟩ := seed_acc h.live h.placed pos h.access r.pool
    r.reads h.fits r.dst r.value
  have path : Path base s (oneEvents true s) (oneStage true s) := first
  have ready := h.advance path g.stack (g.live.trans h.live)
  refine ⟨path,⟨ready,value,?_⟩,g.kept.pass,impact.passFrame,progress⟩
  rw [g.pc,pos,BitVec.add_assoc]
  rfl

def seedCost (n : Nat) := n * 42 + 43

theorem Seeding.initialize (a : Seeding base b k xs 0 s)
    (d : Seeding base b k xs 0 t) :
    ∃ u v, ∃ es : List InstructionObservation, es.length = seedCost b.count ∧
      Path base s es u ∧ Path base t es v ∧
      Initialized base b k xs u ∧ Initialized base b k xs v ∧
      InPass s u ∧ InPass t v ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory v) := by
  obtain ⟨u,v,e,len,p,q,a1,d1,sa,sd,fa,fd⟩ :=
    Seeding.all b.count a d (Nat.zero_add _)
  obtain ⟨l,l1,l2,l3,l4⟩ := a1.finish
  obtain ⟨r,r1,r2,r3,r4⟩ := d1.finish
  have trace := (a1.public d1).one true l4 r4
  rw [← trace] at r
  refine ⟨oneStage true u,oneStage true v,e ++ oneEvents true u,?_,
    p.append l,q.append r,l1,r1,sa.trans l2,sd.trans r2,fa.trans l3,fd.trans r3⟩
  rw [List.length_append,len,init_length,seedCost]

#print axioms Seeding.finish
#print axioms Seeding.initialize

end Crypto.BlsMillerLoop.ARM64
