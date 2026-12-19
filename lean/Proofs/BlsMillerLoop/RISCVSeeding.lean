import Proofs.BlsMillerLoop.RISCVActive
import Proofs.BlsMillerLoop.RISCVSeedCompare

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

theorem Active.bump (h : Active start b k s) (phase : Sweep) (hi : i < b.count)
    (pos : s.pc = start.pc + BitVec.ofNat 64 phase.bumpAt) (row : OnRow b i s) :
    let u := phase.advance s
    Path start s (phase.events s) u ∧ Advanced phase start.pc b i s u ∧
    Active start b k u ∧ CounterWrite k (memory s) (memory u) ∧
    PassFrame b k (memory s) (memory u) := by
  have layout := h.layout
  have room : k.link ≤ k.own := by omega
  have front := phase.replay h.placed.wrapper pos
  have path : Path start s (phase.events s) (phase.advance s) := (.wrapper front)
  have result := phase.advanced h.access.frame.buffers hi pos row.position row.left
  have effect : CounterWrite k (memory s) (memory (phase.advance s)) :=
    result.write
  have f := effect.passFrame b h.fits room
  exact ⟨path,result,h.advance path result.stack,effect,f⟩

structure Seeding (start : CPU) (b : Buffers) (k : Stack) (xs : List Pair) (i : Nat)
    (s : Crypto.RISCV64.CPU) : Prop where
  active : Active start b k s
  value : Seeded b xs (memory s) i
  pool : OnePool b k (memory s) (poolAddr start.pc)
  reads : Allows (fun p => s.mem.canRead p 1 = true) (copiedRegion (poolAddr start.pc) 6)
  aligned : (poolAddr start.pc).toNat % 8 = 0
  dst : s.reg 9 = b.f
  row : OnRow b i s
  pos : s.pc = start.pc + BitVec.ofNat 64 (if i < b.count then Sweep.seed.repeatAt else Sweep.seed.leaveAt)

def seedStep (s : Crypto.RISCV64.CPU) := Sweep.seed.advance (rowStage s)
def seedEvents (s : Crypto.RISCV64.CPU) := rowEvents s ++ Sweep.seed.events (rowStage s)

attribute [local irreducible] rowStage Sweep.advance

theorem Seeding.step (r : Seeding start b k xs i s) (hi : i < b.count) :
    let u := rowStage s
    let t := seedStep s
    Path start s (seedEvents s) t ∧ Seeding start b k xs (i+1) t ∧
    InPass s t ∧ PassFrame b k (memory s) (memory t) ∧
    RowProgress s ∧ (∃ m, SeedBlock s u 80#64 m) ∧ Advanced .seed start.pc b i u t := by
  have h := r.active
  have pos : s.pc = start.pc + BitVec.ofNat 64 40 := by
    rw [r.pos,if_pos hi]
    rfl
  obtain ⟨first,progress,g,impact,seed⟩ := seed_row h.placed.wrapper pos h.access r.pool
    r.reads h.fits hi r.row.position r.value h.aligned r.aligned
  have path : Path start s (rowEvents s) (rowStage s) := (.wrapper first)
  have middle := h.advance path g.stack
  have next : (rowStage s).pc = start.pc + BitVec.ofNat 64 Sweep.seed.bumpAt := by
    rw [g.pc,pos,BitVec.add_assoc]
    rfl
  have layout := h.layout
  have row := r.row.keep g.kept
  obtain ⟨back,adv,ready,eff,f⟩ := middle.bump .seed hi next row
  have all := path.append back
  have frame := impact.passFrame.trans f
  have saved := g.kept.pass.trans adv.kept
  refine ⟨all,⟨ready,eff.seed h.fits (by omega) h.access.frame seed,
    r.pool.keep frame.fixed,fun p hit => keep_read all p (r.reads p hit),r.aligned,
    saved.s9.trans r.dst,adv.onRow,adv.pc⟩,saved,frame,progress,⟨_,g⟩,adv⟩

#print axioms Active.bump
#print axioms Seeding.step

end Crypto.BlsMillerLoop.RISCV64
