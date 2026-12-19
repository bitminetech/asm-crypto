import Proofs.BlsMillerLoop.X86Entry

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

theorem Entry.begin (e : Entry s auth) (args : AtEntry (buffers s) (memory s) xs) :
    Path s auth s (captureEvents s) (captured s) ∧ Captured s (captured s) ∧
    Engine s auth (buffers s) (stack s) (memory s) (captured s) ∧
    Seeding s auth (buffers s) (stack s) xs 0 (captured s) ∧
    ParamData s auth (buffers s) (stack s) (memory s) := by
  obtain ⟨path,h,a⟩ := e.capture
  have localWrite := h.localWrite e.fits
  have fixed := localWrite.fixed (buffers s) e.fits
  have result : Engine s auth (buffers s) (stack s) (memory s) (captured s) :=
    ⟨a,e.calls.after path,e.point.after path fixed,e.fields.after path fixed,h.args⟩
  refine ⟨path,h,result,⟨a,localWrite.seed e.fits e.access.frame args,e.one.keep fixed,
    e.reads,h.args.acc,h.row,?_⟩,
    e.param⟩
  rw [if_pos e.access.frame.buffers.nonempty,h.pc];rfl

#print axioms Entry.begin

end Crypto.BlsMillerLoop.X86_64
