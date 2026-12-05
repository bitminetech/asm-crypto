import Proofs.KzgDomain.RISCVInvocation
import Proofs.RISCV64.LinkedExecution

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (ExtendedOp Images Loaded Replay checkFragment)
open Crypto.Kzg.RootsOfUnity.RISCV64 (Op runCode)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)

def projectWrapper : Op → Option ExtendedOp
  | .core op => some op
  | .shiftLeft .. => none

def images (base : Addr) : Images Unit where
  bytes _ := riscvInstructions
  address _ := base
  decoder _ := fun bytes => (decodeChunk bytes).bind projectWrapper

def rootFragment := (prepareRoots ++ [rootsCall]).filterMap projectWrapper
def reversalFragment := (prepareReversal ++ [reversalCall]).filterMap projectWrapper
def finishFragment := finishCode.filterMap projectWrapper

set_option maxRecDepth 8192 in
theorem exact_fragments (base : Addr) :
    checkFragment (images base) () 0 rootFragment = true ∧
      checkFragment (images base) () (riscvRootsCall + 4) reversalFragment = true ∧
      checkFragment (images base) () (riscvReversalCall + 4) finishFragment = true := by
  change checkFragment (images 0) () 0 rootFragment = true ∧
      checkFragment (images 0) () (riscvRootsCall + 4) reversalFragment = true ∧
      checkFragment (images 0) () (riscvReversalCall + 4) finishFragment = true
  decide +kernel

theorem lifted_execute (ops : List ExtendedOp) (s : CPU) :
    execute ops s = runCode (ops.map Op.core) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons head tail ih => exact ih (head.step s)

theorem roots_fragment_exec (s : CPU) : execute rootFragment s = rootsCall.step (rootsReady s) := by
  rw [lifted_execute]
  have code : rootFragment.map Op.core = prepareRoots ++ [rootsCall] := by decide +kernel
  rw [code, Crypto.Kzg.RootsOfUnity.RISCV64.run_append, prepare_roots_effect]
  rfl

theorem reversal_fragment_exec (s : CPU) : execute reversalFragment s = reversalCall.step (reversalReady s) := by
  rw [lifted_execute]
  have code : reversalFragment.map Op.core = prepareReversal ++ [reversalCall] := by decide +kernel
  rw [code, Crypto.Kzg.RootsOfUnity.RISCV64.run_append, prepare_reversal_effect]
  rfl

theorem finish_fragment_exec (s : CPU) : execute finishFragment s = Crypto.Kzg.FrInverse.RISCV64.afterFrame 0 s := by
  change Crypto.Kzg.FrInverse.RISCV64.run (Crypto.Kzg.FrInverse.RISCV64.epilogue 0) s = _
  exact Crypto.Kzg.FrInverse.RISCV64.frame_exit 0 s

theorem Invocation.parent_loaded {base : Addr} {s : CPU} (c : Invocation base s) : Loaded (images base) s.mem := by
  constructor
  · intro _
    exact c.wrapperBytes
  · intro site j inside
    cases site
    change j < Crypto.Keccak256.byteLength riscvInstructions at inside
    let p := base + BitVec.ofNat 64 j
    have code : fixedRegion base p := .inl (Crypto.ARM64.Imported.caller_region_contains_offset _ c.codeValid j
      (by change j < Crypto.Keccak256.byteLength riscvInstructions + 2; omega))
    change (((s.mem.perm p).w && !(s.mem.perm p).x) = false)
    cases h : ((s.mem.perm p).w && !(s.mem.perm p).x)
    · rfl
    · rcases c.permissions.write p h with stack | table
      · exact (c.stackFixed p stack code).elim
      · exact (c.tableFixed p table code).elim

end Crypto.Kzg.Domain.RISCV64
