import Proofs.BlsFp2MulFpStandard.RISCVABI
import Proofs.BlsPsi2.RISCVScaleAdmission
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp2MulFpStandard.RISCVTrace

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFp6Mul.RISCV64 (view restore_replay)
open Crypto.BlsFp2MulFpStandard.RISCV64 (Path lane offset native destination left right)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem limbs_eq (m : Arm64.Memory) (p : Addr) :
    readLimbs m p = readWords m p := rfl

private theorem lane_low (r : Region) : (lane r false).base = r.base := BitVec.add_zero _

private theorem lane_high (r : Region) : (lane r true).base = r.base + 48#64 := rfl


structure ScaleResult {base : Addr} (c : Crypto.BlsPsi2.RISCV64.Invocation base)
    (t out : CPU) (events : List (List Access)) : Prop where
  circuit : Path (scaleView t) t events out
  returned : out.pc = base+88#64
  stack : out.reg 2 = t.reg 2
  stable : ∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  platform : out.reg 3 = t.reg 3 ∧ out.reg 4 = t.reg 4
  value : (Crypto.BlsFp2Mul.coeffs out.mem (temporary (pointArea c.cpu).base).base).values =
    Crypto.BlsFp2MulFp.reference (Crypto.BlsFp2Mul.coeffs t.mem (scratch c.cpu).base).bytes
      (Crypto.BlsFpNeg.ARM64.readWords t.mem (scalarArea base).base).bytes
  unchanged : ∀ p, ¬(temporary (pointArea c.cpu).base).Contains p → ¬(scaleFrame c.cpu).Contains p →
    out.mem.cells p = t.mem.cells p

private theorem scale_output {s out : CPU} {dst src scalar : Addr}
    (result : Crypto.BlsFp2MulFpStandard.RISCV64.SerialResult s out)
    (outAddr : (destination s).base = dst) (inAddr : (left s).base = src)
    (kAddr : (right s).base = scalar) :
    (Crypto.BlsFp2Mul.coeffs out.mem dst).values =
      Crypto.BlsFp2MulFp.reference (Crypto.BlsFp2Mul.coeffs s.mem src).bytes (readWords s.mem scalar).bytes := by
  simp only [Crypto.BlsFp2MulFp.reference, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFpNeg.ofLE_words]
  exact Prod.ext
    (by simpa only [lane_low, outAddr, inAddr, kAddr, limbs_eq] using result.result false)
    (by simpa only [lane_high, outAddr, inAddr, kAddr, limbs_eq] using result.result true)

attribute [local irreducible] native in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem scale_run {base : Addr} {c : Crypto.BlsPsi2.RISCV64.Invocation base} {s t : CPU}
    (e : ScaleEntry c s t)
    (canonical : (Crypto.BlsFp6Neg.readFp2 t.mem (scratch c.cpu).base).canonical) :
    ∃ out, ScaleResult c t out (Crypto.BlsFp2MulFpStandard.RISCV64.trace (scaleView t)) := by
  let inv := scale_invocation e canonical
  let g := scale_geometry e
  let out := Crypto.BlsFp2MulFpStandard.RISCV64.native t
  have path := Crypto.BlsFp2MulFpStandard.RISCV64.native_path inv
  have result := Crypto.BlsFp2MulFpStandard.RISCV64.serial_result inv
  refine ⟨out,⟨path,result.pc.trans e.exit,result.registers 2 (by decide),?_,
    ⟨result.registers 3 (by decide),result.registers 4 (by decide)⟩,?_,?_⟩⟩
  · intro i
    exact result.registers _ (by revert i; decide +kernel)
  · have dst : (destination t).base = (temporary (pointArea c.cpu).base).base := congrArg Region.base g.dst
    have src : (left t).base = (scratch c.cpu).base :=
      (congrArg Region.base g.src).trans (BitVec.add_zero _)
    have scalarAddr : (right t).base = (scalarArea base).base := congrArg Region.base g.scalar
    exact scale_output (s := t) (out := out) result dst src scalarAddr
  · intro p dst stack
    exact result.unchanged p (fun h => h.elim (fun h => stack (g.stack ▸ h)) (fun h => dst (g.dst ▸ h)))

end Crypto.BlsPsi2.RISCV64
