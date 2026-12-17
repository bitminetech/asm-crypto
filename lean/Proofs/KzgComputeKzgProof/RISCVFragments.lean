import Proofs.KzgComputeKzgProof.RISCVCode
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.RISCV64.LinkedExecution

set_option autoImplicit false

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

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
theorem parse_checked (base : Addr) : checkFragment (images base) () 52 parseFragment = true := by
  change checkFragment (images 0) () 52 parseFragment = true
  decide +kernel

theorem parse_lift : parseFragment.map Op.core = prepareParse ++ [parseCall] := by decide +kernel

def statusFragment := ([statusBranch]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem status_checked (base : Addr) : checkFragment (images base) () 72 statusFragment = true := by
  change checkFragment (images 0) () 72 statusFragment = true
  decide +kernel

theorem status_lift : statusFragment.map Op.core = [statusBranch] := by decide +kernel

def decodeFragment := (prepareDecode ++ [decodeCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem decode_checked (base : Addr) : checkFragment (images base) () 74 decodeFragment = true := by
  change checkFragment (images 0) () 74 decodeFragment = true
  decide +kernel

theorem decode_lift : decodeFragment.map Op.core = prepareDecode ++ [decodeCall] := by decide +kernel

def decodedFragment := ([decodeBranch]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem decoded_checked (base : Addr) : checkFragment (images base) () 90 decodedFragment = true := by
  change checkFragment (images 0) () 90 decodedFragment = true
  decide +kernel

theorem decoded_lift : decodedFragment.map Op.core = [decodeBranch] := by decide +kernel

def openingFragment := (prepareOpening ++ [openingCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem opening_checked (base : Addr) : checkFragment (images base) () 92 openingFragment = true := by
  change checkFragment (images 0) () 92 openingFragment = true
  decide +kernel

theorem opening_lift : openingFragment.map Op.core = prepareOpening ++ [openingCall] := by decide +kernel

def compressFragment := (prepareCompress ++ [compressCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem compress_checked (base : Addr) : checkFragment (images base) () 114 compressFragment = true := by
  change checkFragment (images 0) () 114 compressFragment = true
  decide +kernel

theorem compress_lift : compressFragment.map Op.core = prepareCompress ++ [compressCall] := by decide +kernel

def encodeFragment := (prepareEncode ++ [encodeCall]).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem encode_checked (base : Addr) : checkFragment (images base) () 124 encodeFragment = true := by
  change checkFragment (images 0) () 124 encodeFragment = true
  decide +kernel

theorem encode_lift : encodeFragment.map Op.core = prepareEncode ++ [encodeCall] := by decide +kernel

def successFragment := (success).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem success_checked (base : Addr) : checkFragment (images base) () 134 successFragment = true := by
  change checkFragment (images 0) () 134 successFragment = true
  decide +kernel

theorem success_lift : successFragment.map Op.core = success := by decide +kernel

def finishFragment := (finishCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem finish_checked (base : Addr) : checkFragment (images base) () 136 finishFragment = true := by
  change checkFragment (images 0) () 136 finishFragment = true
  decide +kernel

theorem finish_lift : finishFragment.map Op.core = finishCode := by decide +kernel

def shortFragment := (shortCode).filterMap projectWrapper
set_option maxRecDepth 20000 in
theorem short_checked (base : Addr) : checkFragment (images base) () 166 shortFragment = true := by
  change checkFragment (images 0) () 166 shortFragment = true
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

end Crypto.Kzg.ComputeKzgProof.RISCV64
