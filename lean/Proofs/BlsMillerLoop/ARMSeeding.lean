import Proofs.BlsMillerLoop.ARMActive
import Proofs.BlsMillerLoop.ARMSeedCompare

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

theorem Active.bump (h : Active base b k s) (phase : Sweep) (hi : i < b.count)
    (pos : s.pc = base + BitVec.ofNat 64 phase.bumpAt) (row : OnRow b i s) :
    let u := phase.advance s
    Path base s (phase.events s) u ∧ Advanced phase base b i s u ∧
    Active base b k u ∧ CounterWrite k (memory s) (memory u) ∧
    PassFrame b k (memory s) (memory u) := by
  have layout := h.layout
  have room : k.link ≤ k.own := by omega
  have front := phase.replay h.live h.placed pos
  have path : Path base s (phase.events s) (phase.advance s) := front
  have result := phase.advanced h.access.frame.buffers hi pos row.position row.left
  have effect : CounterWrite k (memory s) (memory (phase.advance s)) :=
    result.write
  have f := effect.passFrame b h.fits room
  exact ⟨path,result,h.advance path result.stack (result.live.trans h.live),effect,f⟩

structure Seeding (base : Word) (b : Buffers) (k : Stack) (xs : List Pair) (i : Nat)
    (s : Arm64.State) : Prop where
  active : Active base b k s
  value : Seeded b xs (memory s) i
  pool : OnePool b k (memory s) (poolAddr base)
  reads : Allows (fun p => s.mem.canRead p 1 = true) (copiedRegion (poolAddr base) 6)

  dst : s.readReg64 .x19 = b.f
  row : OnRow b i s
  pos : s.pc = base + BitVec.ofNat 64 (if i < b.count then Sweep.seed.repeatAt else Sweep.seed.leaveAt)

def seedStep (s : Arm64.State) := Sweep.seed.advance (rowStage s)
def seedEvents (s : Arm64.State) := rowEvents s ++ Sweep.seed.events (rowStage s)

attribute [local irreducible] rowStage Sweep.advance

theorem Seeding.step (r : Seeding base b k xs i s) (hi : i < b.count) :
    let u := rowStage s
    let t := seedStep s
    Path base s (seedEvents s) t ∧ Seeding base b k xs (i+1) t ∧
    InPass s t ∧ PassFrame b k (memory s) (memory t) ∧
    RowProgress s ∧ (∃ m, SeedBlock s u 156#64 m) ∧ Advanced .seed base b i u t := by
  have h := r.active
  have pos : s.pc = base + BitVec.ofNat 64 52 := by
    rw [r.pos,if_pos hi]
    rfl
  obtain ⟨first,progress,g,impact,seed⟩ := seed_row h.live h.placed pos h.access r.pool
    r.reads h.fits hi r.row.position r.value
  have path : Path base s (rowEvents s) (rowStage s) := first
  have middle := h.advance path g.stack (g.live.trans h.live)
  have next : (rowStage s).pc = base + BitVec.ofNat 64 Sweep.seed.bumpAt := by
    rw [g.pc,pos,BitVec.add_assoc]
    rfl
  have layout := h.layout
  have row := r.row.keep g.kept
  obtain ⟨back,adv,ready,eff,f⟩ := middle.bump .seed hi next row
  have all := path.append back
  have frame := impact.passFrame.trans f
  have saved := g.kept.pass.trans adv.kept
  refine ⟨all,⟨ready,eff.seed h.fits (by omega) h.access.frame seed,
    r.pool.keep frame.fixed,fun p hit => keep_read all p 1 (r.reads p hit),
    saved.x19.trans r.dst,adv.onRow,adv.pc⟩,saved,frame,progress,⟨_,g⟩,adv⟩

#print axioms Active.bump
#print axioms Seeding.step

end Crypto.BlsMillerLoop.ARM64
