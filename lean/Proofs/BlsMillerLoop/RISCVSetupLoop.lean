import Proofs.BlsMillerLoop.RISCVRunBits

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
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

structure ParamData (start : CPU) (b : Buffers) (k : Stack) (m : Arm64.Memory) (s : Crypto.RISCV64.CPU) : Prop where
  area : Protected b k ⟨xAddr start.pc,8⟩
  value : m.read64 (xAddr start.pc) = parameter
  read : (Crypto.RISCV64.Access.read (xAddr start.pc) .double).permitted s.mem = true

theorem Engine.parameterValue (e : Engine start b k m s) (pool : ParamData start b k m s) :
    s.mem.read64 (xAddr start.pc) = parameter := by
  refine Eq.trans ?_ pool.value
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  exact pool.area.stable e.point.same _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ pool.area.valid j.val j.isLt)

def initCost (n : Nat) := seedCost n + 4

theorem Engine.setup {other : CPU} (a : Engine start b k m s) (d : Engine other b k n t) (same : start.pc = other.pc)
    (h : Seeding start b k xs 0 s) (g : Seeding other b k xs 0 t)
    (pool : ParamData start b k m s) (pool' : ParamData other b k n t) :
    ∃ u w, ∃ es : Trace, es.length ≤ initCost b.count ∧
      Path start s es u ∧ Path other t es w ∧
      Engine start b k m u ∧ Engine other b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = start.pc + 200#64 ∧
      w.pc = other.pc + 200#64 ∧
      Holds b (memory u) (BlsMillerLoop.start xs) ∧ Holds b (memory w) (BlsMillerLoop.start xs) ∧
      Index 62 u ∧ Index 62 w := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy⟩ := h.initialize g same
  have ux := a.after ax.active p cx.fixed ix
  have uy := d.after ay.active q cy.fixed iy
  have data : ParamData start b k m x :=
    ⟨pool.area,pool.value,p.granted _ pool.read⟩
  have data' : ParamData other b k n y :=
    ⟨pool'.area,pool'.value,q.granted _ pool'.read⟩
  obtain ⟨r1,c1,a1,v1⟩ := ax.begin (ux.parameterValue data) data.read
  obtain ⟨r2,c2,a2,v2⟩ := ay.begin (uy.parameterValue data') data'.read
  have obs : bitEvents x = bitEvents y := by
    rw [bit_events start.pc x ax.pos,bit_events other.pc y ay.pos,same]
  rw [← obs] at r2
  have f1 : PassFrame b k (memory x) (memory (bits x)) := by
    unfold memory;rw [c1.mem];exact (Impact.refl _ _ _).passFrame
  have f2 : PassFrame b k (memory y) (memory (bits y)) := by
    unfold memory;rw [c2.mem];exact (Impact.refl _ _ _).passFrame
  refine ⟨_,_,_,?_,p.append r1,q.append r2,ux.after a1 r1 c1.fixed f1,uy.after a2 r2 c2.fixed f2,
    cx.fixed.trans c1.fixed,cy.fixed.trans c2.fixed,ix.trans f1,iy.trans f2,c1.pc,c2.pc,
    v1,v2,c1.index,c2.index⟩
  rw [List.length_append,limit,bit_length]
  exact Nat.le_refl _

#print axioms Engine.parameterValue
#print axioms Engine.setup

end Crypto.BlsMillerLoop.RISCV64
