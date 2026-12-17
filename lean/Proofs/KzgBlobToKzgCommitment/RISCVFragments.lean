import Proofs.KzgBlobToKzgCommitment.RISCVCode
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.RISCV64.LinkedExecution

set_option autoImplicit false

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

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


def enterFragment := (enterCode ++ [capacityBranch]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem enter_checked (base : Addr) : checkFragment (images base) () 0 enterFragment = true := by
  change checkFragment (images 0) () 0 enterFragment = true
  decide +kernel

theorem enter_lift : enterFragment.map Op.core = enterCode ++ [capacityBranch] := by decide +kernel

def parseFragment := (prepareParse ++ [parseCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem parse_checked (base : Addr) : checkFragment (images base) () 48 parseFragment = true := by
  change checkFragment (images 0) () 48 parseFragment = true
  decide +kernel

theorem parse_lift : parseFragment.map Op.core = prepareParse ++ [parseCall] := by decide +kernel

def statusFragment := ([statusBranch]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem status_checked (base : Addr) : checkFragment (images base) () 68 statusFragment = true := by
  change checkFragment (images 0) () 68 statusFragment = true
  decide +kernel

theorem status_lift : statusFragment.map Op.core = [statusBranch] := by decide +kernel

def lincombFragment := (prepareLincomb ++ [lincombCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem lincomb_checked (base : Addr) : checkFragment (images base) () 70 lincombFragment = true := by
  change checkFragment (images 0) () 70 lincombFragment = true
  decide +kernel

theorem lincomb_lift : lincombFragment.map Op.core = prepareLincomb ++ [lincombCall] := by decide +kernel

def compressFragment := (prepareCompress ++ [compressCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem compress_checked (base : Addr) : checkFragment (images base) () 124 compressFragment = true := by
  change checkFragment (images 0) () 124 compressFragment = true
  decide +kernel

theorem compress_lift : compressFragment.map Op.core = prepareCompress ++ [compressCall] := by decide +kernel

def successFragment := (success).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem success_checked (base : Addr) : checkFragment (images base) () 132 successFragment = true := by
  change checkFragment (images 0) () 132 successFragment = true
  decide +kernel

theorem success_lift : successFragment.map Op.core = success := by decide +kernel

def finishFragment := (finishCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem finish_checked (base : Addr) : checkFragment (images base) () 134 finishFragment = true := by
  change checkFragment (images 0) () 134 finishFragment = true
  decide +kernel

theorem finish_lift : finishFragment.map Op.core = finishCode := by decide +kernel

def shortFragment := (shortCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem short_checked (base : Addr) : checkFragment (images base) () 164 shortFragment = true := by
  change checkFragment (images 0) () 164 shortFragment = true
  decide +kernel

theorem short_lift : shortFragment.map Op.core = shortCode := by decide +kernel

theorem lifted_execute (ops : List ExtendedOp) (s : CPU) :
    execute ops s = runCode (ops.map Op.core) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons head tail ih => exact ih (head.step s)

theorem finish_fragment_exec (s : CPU) : execute finishFragment s = Crypto.Kzg.FrInverse.RISCV64.afterFrame 0 s := by
  change Crypto.Kzg.FrInverse.RISCV64.run (Crypto.Kzg.FrInverse.RISCV64.epilogue 0) s = _
  exact Crypto.Kzg.FrInverse.RISCV64.frame_exit 0 s

end Crypto.Kzg.BlobToKzgCommitment.RISCV64
