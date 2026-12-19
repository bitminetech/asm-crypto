import Proofs.BlsMillerLoop.RISCVSeedPair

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

attribute [local irreducible] rowStage seedStep Sweep.advance oneStage

structure Initialized (start : CPU) (b : Buffers) (k : Stack) (xs : List Pair) (s : Crypto.RISCV64.CPU) : Prop where
  active : Active start b k s
  value : Holds b (memory s) (BlsMillerLoop.start xs)
  pos : s.pc = start.pc + BitVec.ofNat 64 (seedEnd true)

theorem Seeding.finish (r : Seeding start b k xs b.count s) :
    let u := oneStage true s
    Path start s (oneEvents true s) u ∧ Initialized start b k xs u ∧
    InPass s u ∧ PassFrame b k (memory s) (memory u) ∧ LimbProgress true s := by
  have h := r.active
  have pos : s.pc = start.pc + BitVec.ofNat 64 (oneSite true) := by
    rw [r.pos,if_neg (Nat.lt_irrefl _)]
    rfl
  obtain ⟨first,progress,g,impact,value⟩ := seed_acc h.placed.wrapper pos h.access r.pool
    r.reads h.fits r.dst r.value h.aligned r.aligned
  have path : Path start s (oneEvents true s) (oneStage true s) := (.wrapper first)
  have ready := h.advance path g.stack
  refine ⟨path,⟨ready,value,?_⟩,g.kept.pass,impact.passFrame,progress⟩
  rw [g.pc,pos,BitVec.add_assoc]
  rfl

def seedCost (n : Nat) := n * 217 + 307

theorem Seeding.initialize (a : Seeding start b k xs 0 s)
    (d : Seeding other b k xs 0 t) (same : start.pc = other.pc) :
    ∃ u v, ∃ es : Trace, es.length = seedCost b.count ∧
      Path start s es u ∧ Path other t es v ∧
      Initialized start b k xs u ∧ Initialized other b k xs v ∧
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

end Crypto.BlsMillerLoop.RISCV64
