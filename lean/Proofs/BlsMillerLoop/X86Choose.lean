import Proofs.BlsMillerLoop.X86DecisionPath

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

structure ParamData (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack) (m : Arm64.Memory) : Prop where
  area : Protected b k ⟨xAddr start.rip,8⟩
  value : m.read64 (xAddr start.rip) = parameter
  read : ∀ j < 8, CanRead auth (xAddr start.rip + BitVec.ofNat 64 j)

theorem Active.canonicalAt (a : Active start auth b k s) (off : Nat)
    (inside : off < byteLength x86Instructions) :
    canonical (start.rip + BitVec.ofNat 64 off) = true := by
  have fit : off < byteLength (Piece.wrapper.bytes start) := by
    rw [Piece.bytes,common_bytes];exact inside
  exact ((a.placed.execute .wrapper).code off fit).1

theorem Engine.parameterValue (e : Engine start auth b k m s) (pool : ParamData start auth b k m) :
    s.mem.readSize .q (xAddr start.rip) = parameter := by
  rw [Crypto.X86_64.byteView_read64]
  refine Eq.trans ?_ pool.value
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  exact pool.area.stable e.point.same _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ pool.area.valid j.val j.isLt)

theorem Engine.choose (e : Engine start auth b k m s) (pool : ParamData start auth b k m)
    (pos : s.rip = start.rip + 1167#64) (idx : Index i s) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) :
    Path start auth s (decisionEvents start.rip) (decision s) ∧
    Engine start auth b k m (decision s) ∧ Decision start.rip i s (decision s) ∧
    PassFrame b k (memory s) (memory (decision s)) ∧
    Holds b (memory (decision s)) v := by
  have value := e.parameterValue pool
  have effect := decision_effect pos e.active.live idx hi value (e.active.canonicalAt 1275 (by decide +kernel))
  have path := decision_replay e.active pos idx hi value pool.read
  have mem : memory (decision s) = memory s := by unfold memory;rw [effect.mem]
  have frame : PassFrame b k (memory s) (memory (decision s)) := by
    rw [mem];exact (Impact.refl _ _ _).passFrame
  have out := e.active.advance path effect.stack effect.live frame.fixed
  exact ⟨path,e.after out path effect.regs frame,effect,frame,by rw [mem];exact vs⟩

#print axioms Active.canonicalAt
#print axioms Engine.parameterValue
#print axioms Engine.choose

end Crypto.BlsMillerLoop.X86_64
