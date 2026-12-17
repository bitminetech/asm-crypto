import Proofs.BlsG2Uncompress.RISCVArithmeticFrame
import Proofs.BlsFp2SquareStandard.RISCVClipped
import Proofs.BlsFp2SquareStandard.RISCVEqual

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp6Mul.RISCV64 (view view_register)
open Crypto.BlsFp2SquareStandard.RISCV64 (Resources Path SamePublic parameters clipped trace traceCount)

theorem square_stable (path : Path a s events t) : Stable s t := by
  induction path with
  | nil => exact .refl _
  | segment _ head _ ih => exact (linked_stable head).trans ih

noncomputable def squareEvents (s : CPU) := trace (view (parameters s) s)

theorem square_length (s : CPU) : (squareEvents s).length = traceCount :=
  BlsFp2SquareStandard.RISCV64.trace_count _

theorem square_public (c d : Resources base) (same : SamePublic c.cpu d.cpu) :
    squareEvents c.cpu = squareEvents d.cpu :=
  BlsFp2SquareStandard.RISCV64.public_trace (clipped c) (clipped d)
    ⟨same.pc, same.stack, same.result, same.input, same.link⟩

structure SquareCall (s t : CPU) : Prop extends ArithmeticFrame s t (parameters s) where
  path : Path s s (squareEvents s) t
  value : (readFp2 t.mem (s.reg 11#5)).bytes =
    packed (BlsFp2SquareStandard.ethlibReference (readFp2 s.mem (s.reg 10#5)).bytes)

theorem run_square (c : Resources base) : ∃ t, SquareCall c.cpu t := by
  let s := c.cpu
  let scope := parameters s
  let child := clipped c
  let result := BlsFp2SquareStandard.RISCV64.complete child.cpu
  obtain ⟨native, effect⟩ := BlsFp2SquareStandard.RISCV64.full_execution child
  obtain ⟨t, path, seen, frame⟩ := BlsFp2SquareStandard.RISCV64.restore_path native
    (show child.cpu = view scope s from rfl)
  have run : Path s s (squareEvents s) t := path.rebase (by intro i; cases i <;> rfl)
  have reg (r : Crypto.RISCV64.Reg) : t.reg r = result.reg r :=
    (view_register _ _ _).symm.trans (congrArg (fun q : CPU => q.reg r) seen.symm)
  refine ⟨t, arithmetic_frame (square_stable run) ((congrArg CPU.pc seen).symm.trans effect.returns)
    ((reg _).trans effect.status) ((reg _).trans effect.stack)
    (fun i => (reg _).trans (effect.saved i))
    ⟨(reg _).trans effect.platform.1, (reg _).trans effect.platform.2⟩ frame, run, ?_⟩
  have eq := effect.value
  change (BlsFp2Mul.coeffs result.mem (s.reg 11#5)).values =
    BlsFp2SquareStandard.ethlibReference (BlsFp2Mul.coeffs (view scope s).mem (s.reg 10#5)).bytes at eq
  rw [show result = view scope t from seen] at eq
  simp only [view_fp2] at eq
  exact bytes_of_values eq

#print axioms square_stable
#print axioms square_length
#print axioms square_public
#print axioms run_square

end Crypto.BlsG2Uncompress.RISCV64
