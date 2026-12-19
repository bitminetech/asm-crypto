import Proofs.BlsMillerLoop.X86RunBits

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
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def initCost (n : Nat) := seedCost n + 1

theorem Engine.setup {other : Cpu} {auth' : Authority} (a : Engine start auth b k m s) (d : Engine other auth' b k n t) (same : start.rip = other.rip)
    (h : Seeding start auth b k xs 0 s) (g : Seeding other auth' b k xs 0 t)
    (_pool : ParamData start auth b k m) (_pool' : ParamData other auth' b k n) :
    ∃ u w, ∃ es : List Event, es.length ≤ initCost b.count ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Engine start auth b k m u ∧ Engine other auth' b k n w ∧
      Fixed s u ∧ Fixed t w ∧
      PassFrame b k (memory s) (memory u) ∧ PassFrame b k (memory t) (memory w) ∧
      u.rip = start.rip + 1038#64 ∧
      w.rip = other.rip + 1038#64 ∧
      Holds b (memory u) (BlsMillerLoop.start xs) ∧ Holds b (memory w) (BlsMillerLoop.start xs) ∧
      Index 62 u ∧ Index 62 w := by
  obtain ⟨x,y,front,limit,p,q,ax,ay,cx,cy,ix,iy⟩ := h.initialize g same
  have ux := a.after ax.active p cx.fixed ix
  have uy := d.after ay.active q cy.fixed iy
  obtain ⟨r1,c1,a1,v1⟩ := ax.begin
  obtain ⟨r2,c2,a2,v2⟩ := ay.begin
  have obs : bitEvents x = bitEvents y := by
    rw [bit_events,bit_events y,ax.pos,ay.pos,same]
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

#print axioms Engine.setup

end Crypto.BlsMillerLoop.X86_64
