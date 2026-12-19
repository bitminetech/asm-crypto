import Proofs.BlsMillerLoop.ARMSeeding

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

attribute [local irreducible] rowStage Sweep.advance oneStage

theorem Seeding.public (a : Seeding base b k xs i s)
    (d : Seeding base b k xs i t) : SeedPublic s t :=
  ⟨by rw [a.pos,d.pos],a.active.top.trans d.active.top.symm,
    a.dst.trans d.dst.symm,a.row.position.trans d.row.position.symm⟩

theorem Seeding.together (a : Seeding base b k xs i s)
    (d : Seeding base b k xs i t) (hi : i < b.count) :
    Path base s (seedEvents s) (seedStep s) ∧
    Path base t (seedEvents s) (seedStep t) ∧
    Seeding base b k xs (i+1) (seedStep s) ∧
    Seeding base b k xs (i+1) (seedStep t) ∧
    InPass s (seedStep s) ∧ InPass t (seedStep t) ∧
    PassFrame b k (memory s) (memory (seedStep s)) ∧
    PassFrame b k (memory t) (memory (seedStep t)) := by
  obtain ⟨p,x1,x2,x3,x4,⟨_,x5⟩,x6⟩ := a.step hi
  obtain ⟨q,y1,y2,y3,y4,⟨_,y5⟩,y6⟩ := d.step hi
  have front := a.public d
  have mid := front.after x5 y5
  have trace : seedEvents s = seedEvents t :=
    congrArg₂ List.append (front.row x4 y4)
      (Sweep.seed.public mid.same mid.stack x6 y6)
  rw [← trace] at q
  exact ⟨p,q,x1,y1,x2,y2,x3,y3⟩

theorem seed_length (s : Arm64.State) : (seedEvents s).length = 42 := by
  rw [seedEvents,List.length_append,row_length,Sweep.length]

theorem Seeding.all (n : Nat) (a : Seeding base b k xs i s)
    (d : Seeding base b k xs i t) (count : i+n = b.count) :
    ∃ u v, ∃ es : List InstructionObservation, es.length = n * 42 ∧ Path base s es u ∧
      Path base t es v ∧ Seeding base b k xs b.count u ∧
      Seeding base b k xs b.count v ∧ InPass s u ∧ InPass t v ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory v) := by
  induction n generalizing i s t with
  | zero =>
    rw [Nat.add_zero] at count
    subst i
    exact ⟨s,t,[],rfl,.nil s a.active.live,.nil t d.active.live,a,d,
      by constructor <;> rfl,by constructor <;> rfl,
      (Impact.refl _ _ _).passFrame,(Impact.refl _ _ _).passFrame⟩
  | succ n ih =>
    obtain ⟨p,q,h,g,x,y,f,l⟩ := a.together d (by omega)
    obtain ⟨u,v,es,len,r,z,k1,k2,x1,y1,f1,l1⟩ := ih h g (by omega)
    refine ⟨u,v,seedEvents s ++ es,?_,p.append r,q.append z,k1,k2,x.trans x1,y.trans y1,
      f.trans f1,l.trans l1⟩
    rw [List.length_append,seed_length,len,Nat.succ_mul,Nat.add_comm]

#print axioms Seeding.public
#print axioms Seeding.together
#print axioms seed_length
#print axioms Seeding.all

end Crypto.BlsMillerLoop.ARM64
