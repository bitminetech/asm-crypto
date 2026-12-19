import Proofs.BlsMillerLoop.RISCVCaptureEvents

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

structure Entry (s : CPU) : Prop where
  fits : (stack s).fits
  access : BlsMillerLoop.Access (buffers s) (stack s).full
    (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  calls : Calls s (buffers s) (stack s) s
  point : PointData s (buffers s) (stack s) (memory s) s
  fields : FieldData s (buffers s) (stack s) (memory s) s
  one : OnePool (buffers s) (stack s) (memory s) (poolAddr s.pc)
  reads : Allows (fun p => s.mem.canRead p 1 = true) (copiedRegion (poolAddr s.pc) 6)
  param : ParamData s (buffers s) (stack s) (memory s) s

  placed : Mapped s s
  oneAligned : (poolAddr s.pc).toNat % 8 = 0
  link : (s.reg 1).toNat % 2 = 0

open Crypto.ARM64.Imported (caller_region_write caller_region_read)

theorem Entry.bodyAligned (e : Entry s) : (stack s).body.toNat % 8 = 0 := by
  have k : (stack s).body.toNat % 16 = 0 := by
    simpa [Stack.child,stack,Stack.body] using e.calls.stackAligned
  omega

theorem Entry.writes (e : Entry s) : Writes s := by
  intro n hn fit
  have w : s.mem.canWrite ((stack s).body + BitVec.ofNat 64 n) 8 = true :=
    caller_region_write _ _ (Stack.local_valid e.fits)
      (fun p hit => e.access.writes p (.inr (.inr (.inl (Stack.local_in e.fits p hit))))) _ _ fit
  simp [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,w]
  have := e.bodyAligned
  omega

theorem Entry.savedReads (e : Entry s) (a : Active s (buffers s) (stack s) t) : Reads t := by
  intro n hn fit
  rw [a.top]
  have r : t.mem.canRead ((stack s).body + BitVec.ofNat 64 n) 8 = true :=
    caller_region_read _ _ (Stack.local_valid e.fits)
      (fun p hit => a.access.reads p (.inr (.inr (.inr (Stack.local_in e.fits p hit))))) _ _ fit
  simp [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,r]
  have := e.bodyAligned
  omega

theorem Entry.capture (e : Entry s) :
    Path s s (captureEvents s) (captured s) ∧ Captured s (captured s) ∧
    Active s (buffers s) (stack s) (captured s) := by
  have h := capture_effect s
  have run : Path s s (captureEvents s) (captured s) :=
    .wrapper (fragment_observations capture_checked (by simp) e.placed.wrapper (capture_grants e.writes))
  exact ⟨run,h,⟨e.access.frame,fun p hit => keep_read run p (e.access.reads p hit),
    fun p hit => keep_write run p (e.access.writes p hit)⟩,
    run.mapped e.placed,e.fits,h.top,⟨rfl,rfl⟩,e.calls.aligned⟩

#print axioms Entry.bodyAligned
#print axioms Entry.writes
#print axioms Entry.savedReads
#print axioms Entry.capture

end Crypto.BlsMillerLoop.RISCV64
