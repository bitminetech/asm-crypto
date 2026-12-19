import Proofs.BlsMillerLoop.X86SeedPair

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
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {other : Cpu} {auth' : Authority}

attribute [local irreducible] rowStage seedStep Sweep.advance oneStage

structure Initialized (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack) (xs : List Pair) (s : X86.Cpu) : Prop where
  active : Active start auth b k s
  value : Holds b (memory s) (BlsMillerLoop.start xs)
  pos : s.rip = start.rip + BitVec.ofNat 64 (seedEnd true)

theorem Seeding.finish (r : Seeding start auth b k xs b.count s) :
    let u := oneStage true s
    Path start auth s (oneEvents true s) u ∧ Initialized start auth b k xs u ∧
    InPass s u ∧ PassFrame b k (memory s) (memory u) ∧ LimbProgress true s := by
  have h := r.active
  have pos : s.rip = start.rip + BitVec.ofNat 64 (oneSite true) := by
    rw [r.pos,if_neg (Nat.lt_irrefl _)]
    rfl
  obtain ⟨first,progress,g,impact,value⟩ := seed_acc h.live h.placed pos h.access r.pool
    r.reads h.fits r.dst r.value
  have path : Path start auth s (oneEvents true s) (oneStage true s) := (.wrapper first)
  have ready := h.advance path g.stack g.live impact.outside
  refine ⟨path,⟨ready,value,?_⟩,g.kept.pass,impact.passFrame,progress⟩
  rw [g.pc,pos,BitVec.add_assoc]
  rfl

def seedCost (n : Nat) := n * 129 + 148

theorem Seeding.initialize (a : Seeding start auth b k xs 0 s)
    (d : Seeding other auth' b k xs 0 t) (same : start.rip = other.rip) :
    ∃ u v, ∃ es : List Event, es.length = seedCost b.count ∧
      Path start auth s es u ∧ Path other auth' t es v ∧
      Initialized start auth b k xs u ∧ Initialized other auth' b k xs v ∧
      InPass s u ∧ InPass t v ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory v) := by
  obtain ⟨u,v,e,len,p,q,a1,d1,sa,sd,fa,fd⟩ :=
    Seeding.all b.count a d same (Nat.zero_add _)
  obtain ⟨l,l1,l2,l3,l4⟩ := a1.finish
  obtain ⟨r,r1,r2,r3,r4⟩ := d1.finish
  have trace := (a1.public d1 same).one true l4 r4
  rw [← trace] at r
  refine ⟨oneStage true u,oneStage true v,e ++ oneEvents true u,?_,
    p.append l,q.append r,l1,r1,sa.trans l2,sd.trans r2,fa.trans l3,fd.trans r3⟩
  rw [List.length_append,len,init_length,seedCost]

#print axioms Seeding.finish
#print axioms Seeding.initialize

end Crypto.BlsMillerLoop.X86_64
