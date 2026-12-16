import Proofs.KzgExtendedCells.RISCVInvocation
import Proofs.KzgExtendedCells.RISCVLayout
import Proofs.RISCV64.LinkedExecution

set_option autoImplicit false

namespace Crypto.Kzg.ExtendedCells.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (ExtendedOp Images Loaded Replay checkFragment)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode decodeChunk)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)

def projectWrapper : Op → Option ExtendedOp
  | .core op => some op
  | .shiftLeft .. => none

def images (base : Addr) : Images Unit where
  bytes _ := riscvInstructions
  address _ := base
  decoder _ := fun bytes => (decodeChunk bytes).bind projectWrapper

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (nearCall)


def enterFragment := (enterCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem enter_checked (base : Addr) : checkFragment (images base) () 0 enterFragment = true := by
  change checkFragment (images 0) () 0 enterFragment = true
  decide +kernel

theorem enter_lift : enterFragment.map Op.core = enterCode := by decide +kernel

def padFragment := (padCode ++ [padBranch]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem pad_checked (base : Addr) : checkFragment (images base) () 42 padFragment = true := by
  change checkFragment (images 0) () 42 padFragment = true
  decide +kernel

theorem pad_lift : padFragment.map Op.core = padCode ++ [padBranch] := by decide +kernel

def rootsFragment := (prepareRoots ++ [rootsCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem roots_checked (base : Addr) : checkFragment (images base) () 60 rootsFragment = true := by
  change checkFragment (images 0) () 60 rootsFragment = true
  decide +kernel

theorem roots_lift : rootsFragment.map Op.core = prepareRoots ++ [rootsCall] := by decide +kernel

def fftFragment := (prepareFft ++ [fftCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem fft_checked (base : Addr) : checkFragment (images base) () 76 fftFragment = true := by
  change checkFragment (images 0) () 76 fftFragment = true
  decide +kernel

theorem fft_lift : fftFragment.map Op.core = prepareFft ++ [fftCall] := by decide +kernel

def reversalFragment := (prepareReversal ++ [reversalCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem reversal_checked (base : Addr) : checkFragment (images base) () 100 reversalFragment = true := by
  change checkFragment (images 0) () 100 reversalFragment = true
  decide +kernel

theorem reversal_lift : reversalFragment.map Op.core = prepareReversal ++ [reversalCall] := by decide +kernel

def initFragment := (initEncode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem init_checked (base : Addr) : checkFragment (images base) () 122 initFragment = true := by
  change checkFragment (images 0) () 122 initFragment = true
  decide +kernel

theorem init_lift : initFragment.map Op.core = initEncode := by decide +kernel

def encodeFragment := (prepareEncode ++ [encodeCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem encode_checked (base : Addr) : checkFragment (images base) () 124 encodeFragment = true := by
  change checkFragment (images 0) () 124 encodeFragment = true
  decide +kernel

theorem encode_lift : encodeFragment.map Op.core = prepareEncode ++ [encodeCall] := by decide +kernel

def nextFragment := (nextEncode ++ [encodeBranch]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem next_checked (base : Addr) : checkFragment (images base) () 132 nextFragment = true := by
  change checkFragment (images 0) () 132 nextFragment = true
  decide +kernel

theorem next_lift : nextFragment.map Op.core = nextEncode ++ [encodeBranch] := by decide +kernel

def finishFragment := (finishCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem finish_checked (base : Addr) : checkFragment (images base) () 146 finishFragment = true := by
  change checkFragment (images 0) () 146 finishFragment = true
  decide +kernel

theorem finish_lift : finishFragment.map Op.core = finishCode := by decide +kernel
theorem lifted_execute (ops : List ExtendedOp) (s : CPU) :
    execute ops s = runCode (ops.map Op.core) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons head tail ih => exact ih (head.step s)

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
    change (((s.mem.perm (base + BitVec.ofNat 64 j)).w &&
      !(s.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
    have exec := (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp c.wrapperExec j (by
      change j < Crypto.Keccak256.byteLength riscvInstructions + 2; omega)
    change (s.mem.perm (base + BitVec.ofNat 64 j)).x = true at exec
    simp [exec]


end Crypto.Kzg.ExtendedCells.RISCV64
