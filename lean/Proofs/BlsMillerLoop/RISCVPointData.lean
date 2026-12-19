import Proofs.BlsMillerLoop.RISCVFieldCall
import Proofs.BlsMillerLoop.RISCVPointPair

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

structure PointData (start : CPU) (b : Buffers) (k : Stack)
    (m : Arm64.Memory) (s : Crypto.RISCV64.CPU) : Prop where
  room : 2784 ≤ k.depth
  table : ∀ add, PointTable b k start add m
  reads : ∀ add, PointReads start add s
  same : Preserves b k m (memory s)

  suffix : ∀ t : CPU, t.pc = stepBase true start.pc →
    BlsMillerAdd.RISCV64.Suffix (BlsMiller.RISCV64.sumAnchor t).pc m

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Add (riscvInstructions riscvReturnFetchSuffix)

theorem PointData.sumSuffix (h : PointData start b k m s) (pos : s.pc = stepBase true start.pc) :
    BlsMillerAdd.RISCV64.Suffix (BlsMiller.RISCV64.sumAnchor s).pc s.mem := by
  intro j fit
  have size : BlsG2Add.riscvReturnFetchSuffix.size = 2 := rfl
  have code := ((h.table true).regions.move pos).1 (.sum rfl .wrapper)
  have cells := code.stable h.same _
    (caller_region_contains_offset _ code.valid (byteLength BlsG2Add.riscvInstructions + j)
      (by change _ < byteLength BlsG2Add.riscvInstructions + 2;omega))
  exact (Crypto.ARM64.Imported.read8_of_cell _ cells).trans (h.suffix s pos j fit)

theorem PointData.after (h : PointData start b k m s)
    (path : Path start s es t) (fixed : Preserves b k (memory s) (memory t)) :
    PointData start b k m t := by
  refine ⟨h.room,h.table,?_,h.same.trans fixed,h.suffix⟩
  intro add
  have z := h.reads add
  exact ⟨fun op i a f => path.granted _ (z.pool op i a f),
    fun i a f => path.granted _ (z.neg i a f),
    fun g i a f => path.granted _ (z.one g i a f)⟩

theorem PointData.ready (h : PointData start b k m s)
    (v : FieldReady b k start s) (sa : k.child.toNat % 16 = 0)
    (pos : s.pc = stepBase add start.pc) : PointReady b k start add s :=
  ⟨v.aligned,v.fits,v.top,sa,pos,h.reads add,v.placed,v.access⟩

#print axioms PointData.sumSuffix
#print axioms PointData.after
#print axioms PointData.ready

end Crypto.BlsMillerLoop.RISCV64
