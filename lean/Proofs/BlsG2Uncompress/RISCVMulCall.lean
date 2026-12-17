import Proofs.BlsG2Uncompress.RISCVArithmeticFrame
import Proofs.BlsFp2MulStandard.RISCVClipped
import Proofs.BlsFp2MulStandard.RISCVEqual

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
open Crypto.BlsFp2MulStandard.RISCV64 (Resources Path SamePublic parameters clipped trace traceCount)

theorem mul_stable (path : Path a s events t) : Stable s t := by
  induction path with
  | nil => exact .refl _
  | segment _ head _ ih => exact (linked_stable head).trans ih

noncomputable def mulEvents (s : CPU) := trace (view (parameters s) s)

theorem mul_length (s : CPU) : (mulEvents s).length = traceCount :=
  BlsFp2MulStandard.RISCV64.trace_count _

theorem mul_public (c d : Resources base) (same : SamePublic c.cpu d.cpu) :
    mulEvents c.cpu = mulEvents d.cpu :=
  BlsFp2MulStandard.RISCV64.public_trace (clipped c) (clipped d)
    ⟨same.pc, same.stack, same.result, same.left, same.right, same.link⟩

structure MulCall (s t : CPU) : Prop extends ArithmeticFrame s t (parameters s) where
  path : Path s s (mulEvents s) t
  value : (readFp2 t.mem (s.reg 12#5)).bytes =
    packed (BlsFp2MulStandard.ethlibReference (readFp2 s.mem (s.reg 10#5)).bytes (readFp2 s.mem (s.reg 11#5)).bytes)

theorem run_mul (c : Resources base) : ∃ t, MulCall c.cpu t := by
  let s := c.cpu
  let scope := parameters s
  let child := clipped c
  let result := BlsFp2MulStandard.RISCV64.complete child.cpu
  obtain ⟨native, effect⟩ := BlsFp2MulStandard.RISCV64.full_execution child
  obtain ⟨t, path, seen, frame⟩ := BlsFp2MulStandard.RISCV64.restore_path native
    (show child.cpu = view scope s from rfl)
  have run : Path s s (mulEvents s) t := path.rebase (by intro i; cases i <;> rfl)
  have reg (r : Crypto.RISCV64.Reg) : t.reg r = result.reg r :=
    (view_register _ _ _).symm.trans (congrArg (fun q : CPU => q.reg r) seen.symm)
  refine ⟨t, arithmetic_frame (mul_stable run) ((congrArg CPU.pc seen).symm.trans effect.returns)
    ((reg _).trans effect.status) ((reg _).trans effect.stack)
    (fun i => (reg _).trans (effect.saved i))
    ⟨(reg _).trans effect.platform.1, (reg _).trans effect.platform.2⟩ frame, run, ?_⟩
  have eq := effect.value
  change (BlsFp2Mul.coeffs result.mem (s.reg 12#5)).values =
    BlsFp2MulStandard.ethlibReference (BlsFp2Mul.coeffs (view scope s).mem (s.reg 10#5)).bytes (BlsFp2Mul.coeffs (view scope s).mem (s.reg 11#5)).bytes at eq
  rw [show result = view scope t from seen] at eq
  simp only [view_fp2] at eq
  exact bytes_of_values eq

#print axioms mul_stable
#print axioms mul_length
#print axioms mul_public
#print axioms run_mul

end Crypto.BlsG2Uncompress.RISCV64
