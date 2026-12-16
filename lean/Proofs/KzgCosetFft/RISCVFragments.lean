import Proofs.KzgCosetFft.RISCVWrapper
import Proofs.KzgCosetFft.RISCVLayout
import Proofs.RISCV64.LinkedExecution

set_option autoImplicit false

namespace Crypto.Kzg.CosetFft.RISCV64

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

def enterFragment := (enterCode ++ [branch]).filterMap projectWrapper
set_option maxRecDepth 13000 in
theorem enter_checked (base : Addr) : checkFragment (images base) () 0 enterFragment = true := by
  change checkFragment (images 0) () 0 enterFragment = true
  decide +kernel

theorem enter_lift : enterFragment.map Op.core = enterCode ++ [branch] := by decide +kernel

def forwardFragment := (firstShift ++ [nearCall riscvShiftDelta 52]).filterMap projectWrapper
set_option maxRecDepth 13000 in
theorem forward_checked (base : Addr) : checkFragment (images base) () 44 forwardFragment = true := by
  change checkFragment (images 0) () 44 forwardFragment = true
  decide +kernel

theorem forward_lift : forwardFragment.map Op.core = firstShift ++ [nearCall riscvShiftDelta 52] := by decide +kernel

def transformFragment := (secondFft ++ [nearCall riscvFftDelta 64]).filterMap projectWrapper
set_option maxRecDepth 13000 in
theorem transform_checked (base : Addr) : checkFragment (images base) () 56 transformFragment = true := by
  change checkFragment (images 0) () 56 transformFragment = true
  decide +kernel

theorem transform_lift : transformFragment.map Op.core = secondFft ++ [nearCall riscvFftDelta 64] := by decide +kernel

def jumpFragment := ([skip]).filterMap projectWrapper
set_option maxRecDepth 13000 in
theorem jump_checked (base : Addr) : checkFragment (images base) () 68 jumpFragment = true := by
  change checkFragment (images 0) () 68 jumpFragment = true
  decide +kernel

theorem jump_lift : jumpFragment.map Op.core = [skip] := by decide +kernel

def inverseFragment := ([nearCall riscvFftDelta 70]).filterMap projectWrapper
set_option maxRecDepth 13000 in
theorem inverse_checked (base : Addr) : checkFragment (images base) () 70 inverseFragment = true := by
  change checkFragment (images 0) () 70 inverseFragment = true
  decide +kernel

theorem inverse_lift : inverseFragment.map Op.core = [nearCall riscvFftDelta 70] := by decide +kernel

def scaleFragment := (secondShift ++ [nearCall riscvShiftDelta 86]).filterMap projectWrapper
set_option maxRecDepth 13000 in
theorem scale_checked (base : Addr) : checkFragment (images base) () 74 scaleFragment = true := by
  change checkFragment (images 0) () 74 scaleFragment = true
  decide +kernel

theorem scale_lift : scaleFragment.map Op.core = secondShift ++ [nearCall riscvShiftDelta 86] := by decide +kernel

def finishFragment := (finishCode).filterMap projectWrapper
set_option maxRecDepth 13000 in
theorem finish_checked (base : Addr) : checkFragment (images base) () 90 finishFragment = true := by
  change checkFragment (images 0) () 90 finishFragment = true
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


end Crypto.Kzg.CosetFft.RISCV64
