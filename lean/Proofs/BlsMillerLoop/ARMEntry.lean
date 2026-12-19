import Proofs.BlsMillerLoop.ARMCaptureEvents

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

structure Entry (base : Word) (s : Arm64.State) : Prop where
  fits : (stack s).fits
  access : BlsMillerLoop.Access (buffers s) (stack s).full
    (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  calls : Calls base (buffers s) (stack s) s
  point : PointData base (buffers s) (stack s) (memory s) s
  fields : FieldData base (buffers s) (stack s) (memory s) s
  one : OnePool (buffers s) (stack s) (memory s) (poolAddr base)
  reads : Allows (fun p => s.mem.canRead p 1 = true) (copiedRegion (poolAddr base) 6)
  param : ParamData base (buffers s) (stack s) (memory s) s

  pc : s.pc = base
  aligned : s.spAligned = true
  link : (s.readReg64 .lr).toNat % 4 = 0
  live : s.status = .Running

theorem Entry.stackAligned (e : Entry base s) : (s.sp - 96#64) &&& 15#64 = 0#64 := by
  have sa : (s.sp - 96#64).toNat % 16 = 0 := by
    simpa [Stack.child,Stack.body,stack] using e.calls.stackAligned
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (s.sp - 96#64).toNat &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact sa

theorem Entry.capture (e : Entry base s) :
    Path base s (captureEvents s) (captured s) ∧ Captured s (captured s) ∧
    Active base (buffers s) (stack s) (captured s) := by
  have h := capture_effect s e.aligned e.stackAligned (capture_grants e.fits e.access)
  have loaded : (program base).CodeLoaded s.mem := e.calls.code .wrapper
  have run : Path base s (captureEvents s) (captured s) :=
    fragment_exact loaded capture_checked (by simpa using e.pc) (h.live.trans e.live)
  exact ⟨run,h,⟨e.access.frame,fun p hit => keep_read run p 1 (e.access.reads p hit),
    fun p hit => keep_write run p 1 (e.access.writes p hit)⟩,
    run.keeps_code loaded,e.fits,h.top,⟨rfl,rfl⟩,h.live.trans e.live⟩

#print axioms Entry.stackAligned
#print axioms Entry.capture

end Crypto.BlsMillerLoop.ARM64
