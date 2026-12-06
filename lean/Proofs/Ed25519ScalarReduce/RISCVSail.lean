import Proofs.Ed25519ScalarReduce.RISCVCode
import Proofs.RISCV64.Generated.SailEd25519ScalarReduceDecode
import Proofs.SHA512Block.RISCV64SeedSailPhases

namespace Crypto.Ed25519.ScalarReduce.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)
open LeanRV64D

inductive Fragment where
  | first | second | add | final | restore

def Fragment.code : Fragment → List Op
  | .first => setup ++ mulLowerArgs ++ [jump (mulDelta - 96)]
  | .second => mulUpperArgs ++ [jump (mulDelta - 110)]
  | .add => addArgs ++ [jump (addDelta - 122)]
  | .final => finalArgs ++ [jump (mulDelta - 144)]
  | .restore => release

def Fragment.start : Fragment → Nat
  | .first => 0
  | .second => Fragment.first.code.length
  | .add => Fragment.first.code.length + Fragment.second.code.length
  | .final => Fragment.first.code.length + Fragment.second.code.length + Fragment.add.code.length
  | .restore => Fragment.first.code.length + Fragment.second.code.length + Fragment.add.code.length +
      Fragment.final.code.length

def Fragment.chunks (fragment : Fragment) : List (Array UInt8) :=
  (image.drop fragment.start).take fragment.code.length

set_option maxRecDepth 8192 in
theorem Fragment.checked (fragment : Fragment) : checkFragment fragment.chunks 0 fragment.code = true := by
  cases fragment <;> decide +kernel

set_option maxRecDepth 8192 in
theorem Fragment.forms (fragment : Fragment) :
    (fragment.chunks.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  cases fragment <;> decide +kernel

theorem Fragment.decode (fragment : Fragment) (machine : RegisterMachine) (idx : Nat)
    (profile : DecodeProfile machine) (within : idx < fragment.chunks.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk fragment.chunks machine idx := by
  have idxBound := within
  simp only [Fragment.chunks, List.length_take, List.length_drop] at idxBound
  have below : fragment.start + idx < image.length := by omega
  have hit : fragment.start + idx ∈ checkedEd25519ScalarReduceStarts := by
    rw [← Option.some.inj ed25519scalarreduceDecodeStartsComplete]
    exact List.mem_range.mpr below
  have chunk : fragment.chunks[idx]! = image[fragment.start + idx]! := by
    rw [getElem!_pos fragment.chunks idx within, getElem!_pos image (fragment.start + idx) below]
    simp only [Fragment.chunks, List.getElem_take, List.getElem_drop, Nat.add_comm]
  simpa only [ChunkImageDecodeAt, chunk] using ed25519scalarreduceDecodeAtStarts machine profile _ hit

theorem Fragment.retire (fragment : Fragment) {s : CPU}
    (grants : SegmentAccess fragment.chunks fragment.code s (execute fragment.code s)) :
    SeedPhase s (execute fragment.code s) :=
  SeedPhase.segment grants fragment.checked fragment.forms fragment.decode

end Crypto.Ed25519.ScalarReduce.RISCV64
