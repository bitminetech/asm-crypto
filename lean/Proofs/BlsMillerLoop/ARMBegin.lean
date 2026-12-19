import Proofs.BlsMillerLoop.ARMEntry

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

theorem Entry.begin (e : Entry base s) (args : AtEntry (buffers s) (memory s) xs) :
    Path base s (captureEvents s) (captured s) ∧ Captured s (captured s) ∧
    Engine base (buffers s) (stack s) (memory s) (captured s) ∧
    Seeding base (buffers s) (stack s) xs 0 (captured s) ∧
    ParamData base (buffers s) (stack s) (memory s) (captured s) := by
  obtain ⟨path,h,a⟩ := e.capture
  have localWrite := h.localWrite e.fits
  have fixed := localWrite.fixed (buffers s) e.fits
  have result : Engine base (buffers s) (stack s) (memory s) (captured s) :=
    ⟨a,e.calls.after path,e.point.after path fixed,e.fields.after path fixed,h.args⟩
  refine ⟨path,h,result,⟨a,localWrite.seed e.fits e.access.frame args,e.one.keep fixed,
    fun p hit => keep_read path p 1 (e.reads p hit),h.args.acc,h.row,?_⟩,
    ⟨e.param.area,e.param.value,keep_read path _ 8 e.param.read⟩⟩
  rw [if_pos e.access.frame.buffers.nonempty,h.pc,e.pc];rfl

#print axioms Entry.begin

end Crypto.BlsMillerLoop.ARM64
