import Proofs.BlsMillerLoop.ARMRunBits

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

structure ParamData (base : Word) (b : Buffers) (k : Stack) (m : Arm64.Memory) (s : Arm64.State) : Prop where
  area : Protected b k ⟨xAddr base,8⟩
  value : m.read64 (xAddr base) = parameter
  read : s.mem.canRead (xAddr base) 8 = true

theorem Engine.parameterValue (e : Engine base b k m s) (pool : ParamData base b k m s) :
    s.mem.read64 (xAddr base) = parameter := by
  refine Eq.trans ?_ pool.value
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  exact pool.area.stable e.point.same _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ pool.area.valid j.val j.isLt)

def initCost (n : Nat) := seedCost n + 3

theorem Engine.setup (a : Engine base b k m s) (d : Engine base b k n t)
    (h : Seeding base b k xs 0 s) (g : Seeding base b k xs 0 t)
    (pool : ParamData base b k m s) (pool' : ParamData base b k n t) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ initCost b.count ∧
      Path base s es u ∧ Path base t es w ∧
      Engine base b k m u ∧ Engine base b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.pc = base + 404#64 ∧
      w.pc = base + 404#64 ∧
      Holds b (memory u) (BlsMillerLoop.start xs) ∧ Holds b (memory w) (BlsMillerLoop.start xs) ∧
      Index 62 u ∧ Index 62 w := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy⟩ := h.initialize g
  have ux := a.after ax.active p cx.fixed ix
  have uy := d.after ay.active q cy.fixed iy
  have data : ParamData base b k m x :=
    ⟨pool.area,pool.value,keep_read p _ 8 pool.read⟩
  have data' : ParamData base b k n y :=
    ⟨pool'.area,pool'.value,keep_read q _ 8 pool'.read⟩
  obtain ⟨r1,c1,a1,v1⟩ := ax.begin (ux.parameterValue data) data.read
  obtain ⟨r2,c2,a2,v2⟩ := ay.begin (uy.parameterValue data') data'.read
  have obs : bitEvents x = bitEvents y := by
    rw [bit_events base x ax.pos data.read,bit_events base y ay.pos data'.read,ax.active.top,ay.active.top]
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

end Crypto.BlsMillerLoop.ARM64
