import Proofs.BlsMillerLoop.X86CaptureEvents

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

structure Entry (s : Cpu) (auth : Authority) : Prop where
  fits : (stack s).fits
  access : BlsMillerLoop.Access (buffers s) (stack s).full
    (CanRead auth) (CanWrite auth)
  calls : Calls s auth (buffers s) (stack s) s
  point : PointData s auth (buffers s) (stack s) (memory s) s
  fields : FieldData s auth (buffers s) (stack s) (memory s) s
  one : OnePool (buffers s) (stack s) (memory s) (poolAddr s.rip)
  reads : Allows (CanRead auth) (copiedRegion (poolAddr s.rip) 6)
  param : ParamData s auth (buffers s) (stack s) (memory s)

  placed : Placed s s auth
  live : s.ms = none
  code : CodeFixed (buffers s) (stack s) s
  incoming : Protected (buffers s) (stack s) ⟨s.regs.get .rsp,8⟩
  readLink : Allows (CanRead auth) ⟨s.regs.get .rsp,8⟩
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

theorem Entry.safe (e : Entry s auth) (phase : Sweep) :
    canonical (s.rip + BitVec.ofNat 64 phase.repeatAt) = true := by
  have fit : phase.repeatAt < byteLength (Piece.wrapper.bytes s) := by
    rw [Piece.bytes,common_bytes];cases phase <;> decide +kernel
  exact ((e.placed.execute .wrapper).code _ fit).1

theorem Entry.capture (e : Entry s auth) :
    Path s auth s (captureEvents s) (captured s) ∧ Captured s (captured s) ∧
    Active s auth (buffers s) (stack s) (captured s) := by
  have h := capture_effect s e.live
  have run : Path s auth s (captureEvents s) (captured s) :=
    .wrapper (scalar_observations capture_checked (by simp) (capture_grants e.live e.fits e.access)
      h.live e.placed)
  exact ⟨run,h,e.access,e.placed.keep e.code ((h.localWrite e.fits).fixed _ e.fits),
    e.fits,h.top,⟨rfl,rfl⟩,h.live,e.code,e.safe⟩

#print axioms Entry.safe
#print axioms Entry.capture

end Crypto.BlsMillerLoop.X86_64
