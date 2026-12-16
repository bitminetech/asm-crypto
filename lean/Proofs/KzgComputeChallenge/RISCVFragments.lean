import Proofs.KzgComputeChallenge.RISCVCode
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.RISCV64.LinkedExecution

set_option autoImplicit false

namespace Crypto.Kzg.ComputeChallenge.RISCV64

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

def validateFragment := (prepareValidate ++ [validateCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem validate_checked (base : Addr) : checkFragment (images base) () 70 validateFragment = true := by
  change checkFragment (images 0) () 70 validateFragment = true
  decide +kernel

theorem validate_lift : validateFragment.map Op.core = prepareValidate ++ [validateCall] := by decide +kernel

def pointFragment := ([pointBranch]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem point_checked (base : Addr) : checkFragment (images base) () 84 pointFragment = true := by
  change checkFragment (images 0) () 84 pointFragment = true
  decide +kernel

theorem point_lift : pointFragment.map Op.core = [pointBranch] := by decide +kernel

def hashFragment := (prepareHash ++ [hashCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem hash_checked (base : Addr) : checkFragment (images base) () 86 hashFragment = true := by
  change checkFragment (images 0) () 86 hashFragment = true
  decide +kernel

theorem hash_lift : hashFragment.map Op.core = prepareHash ++ [hashCall] := by decide +kernel

def encodeFragment := (prepareEncode ++ [encodeCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem encode_checked (base : Addr) : checkFragment (images base) () 130 encodeFragment = true := by
  change checkFragment (images 0) () 130 encodeFragment = true
  decide +kernel

theorem encode_lift : encodeFragment.map Op.core = prepareEncode ++ [encodeCall] := by decide +kernel

def successFragment := (success).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem success_checked (base : Addr) : checkFragment (images base) () 148 successFragment = true := by
  change checkFragment (images 0) () 148 successFragment = true
  decide +kernel

theorem success_lift : successFragment.map Op.core = success := by decide +kernel

def finishFragment := (finishCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem finish_checked (base : Addr) : checkFragment (images base) () 150 finishFragment = true := by
  change checkFragment (images 0) () 150 finishFragment = true
  decide +kernel

theorem finish_lift : finishFragment.map Op.core = finishCode := by decide +kernel

def shortFragment := (shortCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem short_checked (base : Addr) : checkFragment (images base) () 180 shortFragment = true := by
  change checkFragment (images 0) () 180 shortFragment = true
  decide +kernel

theorem short_lift : shortFragment.map Op.core = shortCode := by decide +kernel

def invalidFragment := (invalidCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem invalid_checked (base : Addr) : checkFragment (images base) () 212 invalidFragment = true := by
  change checkFragment (images 0) () 212 invalidFragment = true
  decide +kernel

theorem invalid_lift : invalidFragment.map Op.core = invalidCode := by decide +kernel

theorem lifted_execute (ops : List ExtendedOp) (s : CPU) :
    execute ops s = runCode (ops.map Op.core) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons head tail ih => exact ih (head.step s)

theorem finish_fragment_exec (s : CPU) : execute finishFragment s = Crypto.Kzg.FrInverse.RISCV64.afterFrame 0 s := by
  change Crypto.Kzg.FrInverse.RISCV64.run (Crypto.Kzg.FrInverse.RISCV64.epilogue 0) s = _
  exact Crypto.Kzg.FrInverse.RISCV64.frame_exit 0 s

end Crypto.Kzg.ComputeChallenge.RISCV64
