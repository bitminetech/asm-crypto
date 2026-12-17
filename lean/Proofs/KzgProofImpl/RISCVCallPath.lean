import Proofs.KzgProofImpl.RISCVFieldPair

namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

def prepared (k : Site) (s : CPU) := execute (arguments k) s

def callEvents (k : Site) (s : CPU) :=
  observations (arguments k) s ++ observations [linkedCall (delta k) (site k)] (prepared k s)

private theorem args_ok (k : Site) :
    checkFragment referenceImages () (startPC k) (arguments k) = true := by
  cases k with
  | shift => exact fragments.shiftArgsOK
  | den => exact fragments.denArgsOK
  | batch => exact fragments.batchArgsOK
  | scale => exact fragments.scaleArgsOK

private theorem jump_ok (k : Site) : checkFragment referenceImages ()
    (site k) [linkedCall (delta k) (site k)] = true := by
  rw [← call_bytes]
  cases k with
  | shift => exact fragments.shiftCallOK
  | den => exact fragments.denCallOK
  | batch => exact fragments.batchCallOK
  | scale => exact fragments.scaleCallOK

variable {c d : Context} {s t : CPU} {k : Site} {i : Nat}


theorem call_path (h : Ready c s) (start : s.pc = c.base + BitVec.ofNat 64 (startPC k)) :
    c.Path s (callEvents k s) (entered k (prepared k s)) := by
  have pc : (prepared k s).pc = c.base + BitVec.ofNat 64 (site k) :=
    (prepare_effect k s).positioned start
  have path : Replay (imagesAt c.entry) s (observations (arguments k) s) (prepared k s) := by
    refine fragment_replay (fragment _ _ _ (args_ok k)) start h.main h.exec ?_
    cases k with
    | shift => rw [arguments,shiftArgs_bytes]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    | den => rw [arguments,denArgs_bytes]; exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
    | batch => rw [arguments,batchArgs_bytes]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    | scale => rw [arguments,scaleArgs_bytes]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

  refine embed_main (path.append (fragment_replay (fragment _ _ _ (jump_ok k)) pc
    (path.keeps_code h.main) (path.keeps_exec (r := ()) h.exec) ?_))
  exact ⟨rfl,trivial⟩

end Crypto.Kzg.ProofImpl.RISCV64
