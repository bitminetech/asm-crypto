import Proofs.KzgComputeBlobKzgProof.RISCVCode
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.RISCV64.LinkedExecution

set_option autoImplicit false

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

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

def validateFragment := (prepareValidate ++ [validateCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem validate_checked (base : Addr) : checkFragment (images base) () 50 validateFragment = true := by
  change checkFragment (images 0) () 50 validateFragment = true
  decide +kernel

theorem validate_lift : validateFragment.map Op.core = prepareValidate ++ [validateCall] := by decide +kernel

def validatedFragment := ([invalidBranch]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem validated_checked (base : Addr) : checkFragment (images base) () 72 validatedFragment = true := by
  change checkFragment (images 0) () 72 validatedFragment = true
  decide +kernel

theorem validated_lift : validatedFragment.map Op.core = [invalidBranch] := by decide +kernel

def parseFragment := (prepareParse ++ [parseCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem parse_checked (base : Addr) : checkFragment (images base) () 74 parseFragment = true := by
  change checkFragment (images 0) () 74 parseFragment = true
  decide +kernel

theorem parse_lift : parseFragment.map Op.core = prepareParse ++ [parseCall] := by decide +kernel

def statusFragment := ([statusBranch]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem status_checked (base : Addr) : checkFragment (images base) () 90 statusFragment = true := by
  change checkFragment (images 0) () 90 statusFragment = true
  decide +kernel

theorem status_lift : statusFragment.map Op.core = [statusBranch] := by decide +kernel

def hashFragment := (prepareHash ++ [hashCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem hash_checked (base : Addr) : checkFragment (images base) () 92 hashFragment = true := by
  change checkFragment (images 0) () 92 hashFragment = true
  decide +kernel

theorem hash_lift : hashFragment.map Op.core = prepareHash ++ [hashCall] := by decide +kernel

def openingFragment := (prepareOpening ++ [openingCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem opening_checked (base : Addr) : checkFragment (images base) () 118 openingFragment = true := by
  change checkFragment (images 0) () 118 openingFragment = true
  decide +kernel

theorem opening_lift : openingFragment.map Op.core = prepareOpening ++ [openingCall] := by decide +kernel

def compressFragment := (prepareCompress ++ [compressCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem compress_checked (base : Addr) : checkFragment (images base) () 140 compressFragment = true := by
  change checkFragment (images 0) () 140 compressFragment = true
  decide +kernel

theorem compress_lift : compressFragment.map Op.core = prepareCompress ++ [compressCall] := by decide +kernel

def successFragment := (success).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem success_checked (base : Addr) : checkFragment (images base) () 150 successFragment = true := by
  change checkFragment (images 0) () 150 successFragment = true
  decide +kernel

theorem success_lift : successFragment.map Op.core = success := by decide +kernel

def finishFragment := (finishCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem finish_checked (base : Addr) : checkFragment (images base) () 152 finishFragment = true := by
  change checkFragment (images 0) () 152 finishFragment = true
  decide +kernel

theorem finish_lift : finishFragment.map Op.core = finishCode := by decide +kernel

def shortFragment := (shortCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem short_checked (base : Addr) : checkFragment (images base) () 182 shortFragment = true := by
  change checkFragment (images 0) () 182 shortFragment = true
  decide +kernel

theorem short_lift : shortFragment.map Op.core = shortCode := by decide +kernel

def invalidFragment := (invalidCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem invalid_checked (base : Addr) : checkFragment (images base) () 214 invalidFragment = true := by
  change checkFragment (images 0) () 214 invalidFragment = true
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

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
