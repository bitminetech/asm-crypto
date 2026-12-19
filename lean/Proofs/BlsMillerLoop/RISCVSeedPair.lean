import Proofs.BlsMillerLoop.RISCVSeeding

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
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {other : CPU}

attribute [local irreducible] rowStage Sweep.advance oneStage

theorem Seeding.public (a : Seeding start b k xs i s)
    (d : Seeding other b k xs i t) (same : start.pc = other.pc) : SeedPublic s t :=
  ⟨by rw [a.pos,d.pos,same],a.active.top.trans d.active.top.symm,
    a.dst.trans d.dst.symm,a.row.position.trans d.row.position.symm⟩

theorem Seeding.together (a : Seeding start b k xs i s)
    (d : Seeding other b k xs i t) (same : start.pc = other.pc) (hi : i < b.count) :
    Path start s (seedEvents s) (seedStep s) ∧
    Path other t (seedEvents s) (seedStep t) ∧
    Seeding start b k xs (i+1) (seedStep s) ∧
    Seeding other b k xs (i+1) (seedStep t) ∧
    InPass s (seedStep s) ∧ InPass t (seedStep t) ∧
    PassFrame b k (memory s) (memory (seedStep s)) ∧
    PassFrame b k (memory t) (memory (seedStep t)) := by
  obtain ⟨p,x1,x2,x3,x4,⟨_,x5⟩,x6⟩ := a.step hi
  obtain ⟨q,y1,y2,y3,y4,⟨_,y5⟩,y6⟩ := d.step hi
  have front := a.public d same
  have mid := front.after x5 y5
  have trace : seedEvents s = seedEvents t :=
    congrArg₂ List.append (front.row x4 y4)
      (Sweep.seed.public mid.same)
  rw [← trace] at q
  exact ⟨p,q,x1,y1,x2,y2,x3,y3⟩

theorem seed_length (s : Crypto.RISCV64.CPU) : (seedEvents s).length = 217 := by
  rw [seedEvents,List.length_append,row_length,Sweep.length]

theorem Seeding.all (n : Nat) (a : Seeding start b k xs i s)
    (d : Seeding other b k xs i t) (same : start.pc = other.pc) (count : i+n = b.count) :
    ∃ u v, ∃ es : Trace, es.length = n * 217 ∧ Path start s es u ∧
      Path other t es v ∧ Seeding start b k xs b.count u ∧
      Seeding other b k xs b.count v ∧ InPass s u ∧ InPass t v ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory v) := by
  induction n generalizing i s t with
  | zero =>
    rw [Nat.add_zero] at count
    subst i
    exact ⟨s,t,[],rfl,.nil s,.nil t,a,d,
      by constructor <;> rfl,by constructor <;> rfl,
      (Impact.refl _ _ _).passFrame,(Impact.refl _ _ _).passFrame⟩
  | succ n ih =>
    obtain ⟨p,q,h,g,x,y,f,l⟩ := a.together d same (by omega)
    obtain ⟨u,v,es,len,r,z,k1,k2,x1,y1,f1,l1⟩ := ih h g (by omega)
    refine ⟨u,v,seedEvents s ++ es,?_,p.append r,q.append z,k1,k2,x.trans x1,y.trans y1,
      f.trans f1,l.trans l1⟩
    rw [List.length_append,seed_length,len,Nat.succ_mul,Nat.add_comm]

#print axioms Seeding.public
#print axioms Seeding.together
#print axioms seed_length
#print axioms Seeding.all

end Crypto.BlsMillerLoop.RISCV64
