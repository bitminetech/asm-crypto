import Proofs.BlsMillerLoop.X86Active
import Proofs.BlsMillerLoop.X86SeedCompare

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

theorem Active.bump (h : Active start auth b k s) (phase : Sweep) (hi : i < b.count)
    (pos : s.rip = start.rip + BitVec.ofNat 64 phase.bumpAt) (row : OnRow b i s) :
    let u := phase.advance s
    Path start auth s (phase.events s) u ∧ Advanced phase start.rip b i s u ∧
    Active start auth b k u ∧ CounterWrite k (memory s) (memory u) ∧
    PassFrame b k (memory s) (memory u) := by
  have layout := h.layout
  have room : k.link ≤ k.own := by omega
  have len : 8 ≤ k.own := by omega
  obtain ⟨r,w⟩ := counter_grants h.access h.top h.fits len
  have front := phase.replay h.live h.placed pos r w
  have path : Path start auth s (phase.events s) (phase.advance s) := (.wrapper front)
  have result := phase.advanced h.access.frame.buffers hi pos row.position row.left h.live (h.safe phase)
  have effect : CounterWrite k (memory s) (memory (phase.advance s)) :=
    result.write h.top h.fits len layout.1
  have f := effect.passFrame b h.fits room
  exact ⟨path,result,h.advance path result.stack result.live f.fixed,effect,f⟩

structure Seeding (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack) (xs : List Pair) (i : Nat)
    (s : X86.Cpu) : Prop where
  active : Active start auth b k s
  value : Seeded b xs (memory s) i
  pool : OnePool b k (memory s) (poolAddr start.rip)
  reads : Allows (CanRead auth) (copiedRegion (poolAddr start.rip) 6)

  dst : s.regs.get .rbx = b.f
  row : OnRow b i s
  pos : s.rip = start.rip + BitVec.ofNat 64 (if i < b.count then Sweep.seed.repeatAt else Sweep.seed.leaveAt)

def seedStep (s : X86.Cpu) := Sweep.seed.advance (rowStage s)
def seedEvents (s : X86.Cpu) := rowEvents s ++ Sweep.seed.events (rowStage s)

attribute [local irreducible] rowStage Sweep.advance

theorem Seeding.step (r : Seeding start auth b k xs i s) (hi : i < b.count) :
    let u := rowStage s
    let t := seedStep s
    Path start auth s (seedEvents s) t ∧ Seeding start auth b k xs (i+1) t ∧
    InPass s t ∧ PassFrame b k (memory s) (memory t) ∧
    RowProgress s ∧ (∃ m, SeedBlock s u 457#64 m) ∧ Advanced .seed start.rip b i u t := by
  have h := r.active
  have pos : s.rip = start.rip + BitVec.ofNat 64 33 := by
    rw [r.pos,if_pos hi]
    rfl
  obtain ⟨first,progress,g,impact,seed⟩ := seed_row h.live h.placed pos h.access r.pool
    r.reads h.fits hi r.row.position r.value
  have path : Path start auth s (rowEvents s) (rowStage s) := (.wrapper first)
  have middle := h.advance path g.stack g.live impact.outside
  have next : (rowStage s).rip = start.rip + BitVec.ofNat 64 Sweep.seed.bumpAt := by
    rw [g.pc,pos,BitVec.add_assoc]
    rfl
  have layout := h.layout
  have row := r.row.keep g.kept impact h.top g.stack h.fits (by omega)
  obtain ⟨back,adv,ready,eff,f⟩ := middle.bump .seed hi next row
  have all := path.append back
  have frame := impact.passFrame.trans f
  have saved := g.kept.pass.trans adv.kept
  refine ⟨all,⟨ready,eff.seed h.fits (by omega) h.access.frame seed,
    r.pool.keep frame.fixed,r.reads,
    saved.rbx.trans r.dst,adv.onRow,adv.pc⟩,saved,frame,progress,⟨_,g⟩,adv⟩

#print axioms Active.bump
#print axioms Seeding.step

end Crypto.BlsMillerLoop.X86_64
