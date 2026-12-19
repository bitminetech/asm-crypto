import Proofs.BlsMillerLoop.RISCVEntry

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

theorem Entry.begin (e : Entry s) (args : AtEntry (buffers s) (memory s) xs) :
    Path s s (captureEvents s) (captured s) ∧ Captured s (captured s) ∧
    Engine s (buffers s) (stack s) (memory s) (captured s) ∧
    Seeding s (buffers s) (stack s) xs 0 (captured s) ∧
    ParamData s (buffers s) (stack s) (memory s) (captured s) := by
  obtain ⟨path,h,a⟩ := e.capture
  have localWrite := h.localWrite e.fits
  have fixed := localWrite.fixed (buffers s) e.fits
  have result : Engine s (buffers s) (stack s) (memory s) (captured s) :=
    ⟨a,e.calls.after path,e.point.after path fixed,e.fields.after path fixed,h.args⟩
  refine ⟨path,h,result,⟨a,localWrite.seed e.fits e.access.frame args,e.one.keep fixed,
    fun p hit => keep_read path p (e.reads p hit),e.oneAligned,h.args.acc,h.row,?_⟩,
    ⟨e.param.area,e.param.value,path.granted _ e.param.read⟩⟩
  rw [if_pos e.access.frame.buffers.nonempty,h.pc];rfl

#print axioms Entry.begin

end Crypto.BlsMillerLoop.RISCV64
