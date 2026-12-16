import Proofs.KzgFft.RISCVCalls

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000



open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op observations runCode scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.Kzg.Fft.RISCV64.Linked (checkFragment fragment_replay)

def prepared (k : Field) (s : CPU) := runCode (arguments k) s

def callEvents (k : Field) (s : CPU) :=
  observations (arguments k) s ++ observations [.core (linkedCall (delta k) (site k))] (prepared k s)

private theorem args_ok (k : Field) :
    checkFragment referenceImages () (startPC k) (arguments k) = true := by
  cases k with
  | mul => exact fragments.productArgsOK
  | sub => exact fragments.diffArgsOK
  | add => exact fragments.sumArgsOK
  | double => exact fragments.doubleArgsOK
  | scale => exact fragments.scaleArgsOK

private theorem jump_ok (k : Field) : checkFragment referenceImages ()
    (site k) [.core (linkedCall (delta k) (site k))] = true := by
  rw [← call_bytes]
  cases k with
  | mul => exact fragments.productCallOK
  | sub => exact fragments.diffCallOK
  | add => exact fragments.sumCallOK
  | double => exact fragments.doubleCallOK
  | scale => exact fragments.scaleCallOK

variable {c d : Context} {s t : CPU} {k : Field} {i : Nat}


theorem call_path (h : Ready c s) (start : s.pc = c.base + BitVec.ofNat 64 (startPC k)) :
    c.Path s (callEvents k s) (entered k (prepared k s)) := by
  have pc : (prepared k s).pc = c.base + BitVec.ofNat 64 (site k) :=
    (prepare_effect k s).positioned start
  have path : Replay (images c.base) s (observations (arguments k) s) (prepared k s) := by
    refine fragment_replay (main_checked c.base (args_ok k)) start h.code h.exec ?_
    cases k with
    | mul => rw [arguments,productArgs_bytes]; exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
    | sub => rw [arguments,diffArgs_bytes]; exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
    | add => rw [arguments,sumArgs_bytes]; exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    | double => rw [arguments,doubleArgs_bytes]; exact ⟨rfl,rfl,rfl,trivial⟩
    | scale => rw [arguments,scaleArgs_bytes]; exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  refine path.append (fragment_replay (main_checked c.base (jump_ok k)) pc
    (path.keeps_code h.code) (Linked.Replay.keeps_exec (r := Piece.main) path h.exec) ?_)
  exact ⟨rfl,trivial⟩

end Crypto.Kzg.Fft.RISCV64
