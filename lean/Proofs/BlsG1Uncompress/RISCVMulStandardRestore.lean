import Proofs.BlsG1Uncompress.RISCVMulStandardView
import Proofs.BlsFpMul.RISCVStandardEqual
import Proofs.BlsFp6Mul.RISCVPolyViewReplay

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement)
open Crypto.Poly1305.RISCV64 (Replay CodeGrants execute fragment_replay)
open Crypto.BlsFp6Mul.RISCV64 (view poly_restore_replay)
open Crypto.BlsFpMul.RISCV64.StandardCall

theorem standard_mul_restore {base : Addr} {actual : CPU} (h : StandardMulCaller base actual) :
    ∃ events out,
      Replay Crypto.BlsFpMul.Standard.riscvInstructions base actual stagedCode events out ∧
      execute stagedCode (mulChild h).cpu = view (scope base (mulChild h).cpu) out ∧
      Result (mulChild h) (execute stagedCode (mulChild h).cpu) ∧
      (∀ p, ¬(scope base (mulChild h).cpu).exclusive p → out.mem.cells p = actual.mem.cells p) := by
  let c := mulChild h
  have runnable : c.cpu.mem.canExec base (Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.riscvInstructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j found
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp c.executable j (by
      change j < Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2
      omega)
  have entry : CodeGrants Crypto.BlsFpMul.Standard.riscvInstructions base c.cpu := ⟨c.codeAlign, runnable⟩
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, path⟩ := fragment_replay (ops := stagedCode) image_checked pc c.code entry (call_grants c.cpu c.data)
  have result := result_from_agreement c path (BorrowAgreement.refl _ _)
  obtain ⟨out, lifted, same, frame⟩ := poly_restore_replay path actual (mulChild_seen h)
  exact ⟨events, out, lifted, same, result, frame⟩


theorem standard_mul_caller_result {base : Addr} {actual out : CPU}
    (h : StandardMulCaller base actual)
    (same : execute stagedCode (mulChild h).cpu = view (scope base (mulChild h).cpu) out)
    (result : Result (mulChild h) (execute stagedCode (mulChild h).cpu)) :
    encoded (Crypto.BlsFpMul.RISCV64.readLimbs out.mem (resultRegion actual).base) = expected actual ∧
    out.reg 10 = 0 ∧ out.pc = actual.reg 1 ∧ out.reg 1 = actual.reg 1 ∧ out.reg 2 = actual.reg 2 ∧
    (∀ r ∈ stableRegisters ++ Crypto.Kzg.FrMul.RISCV64.saveRegs, out.reg r = actual.reg r) := by
  rw [same] at result
  have regions := mul_view_regions base actual
  have output := result.output
  have status := result.status
  have pc := result.pc
  have link := result.link
  have stack := result.stack
  have saved := result.saved
  change encoded (Crypto.BlsFpMul.RISCV64.readLimbs (view (scope base (mulChild h).cpu) out).mem
    (resultRegion (view (scope base actual) actual)).base) = expected (view (scope base actual) actual) at output
  simp only [regions.2.1, expected, leftRegion, rightRegion, Crypto.BlsFp6Mul.RISCV64.view_register,
    Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFpMul.RISCV64.readLimbs,
    Crypto.BlsFp6Mul.RISCV64.restricted_read64] at output
  refine ⟨output, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using status
  · simpa only [Crypto.BlsFp6Mul.RISCV64.view_pc, Crypto.BlsFp6Mul.RISCV64.view_register] using pc
  · simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using link
  · simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using stack
  · intro r hr
    simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using saved r hr


theorem standard_mul_paired {base : Addr} {s t : CPU}
    (hs : StandardMulCaller base s) (ht : StandardMulCaller base t)
    (shared : Crypto.Poly1305.RISCV64.PublicFlow initialRegisters s t) :
    ∃ events outS outT,
      Replay Crypto.BlsFpMul.Standard.riscvInstructions base s stagedCode events outS ∧
      Replay Crypto.BlsFpMul.Standard.riscvInstructions base t stagedCode events outT ∧
      encoded (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (resultRegion s).base) = expected s ∧
      encoded (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (resultRegion t).base) = expected t ∧
      outS.reg 10 = 0 ∧ outT.reg 10 = 0 ∧
      outS.pc = s.reg 1 ∧ outT.pc = t.reg 1 ∧
      (∀ p, ¬(scope base (mulChild hs).cpu).exclusive p → outS.mem.cells p = s.mem.cells p) ∧
      (∀ p, ¬(scope base (mulChild ht).cpu).exclusive p → outT.mem.cells p = t.mem.cells p) ∧
      outS.reg 2 = s.reg 2 ∧ outT.reg 2 = t.reg 2 ∧
      (∀ r ∈ stableRegisters ++ Crypto.Kzg.FrMul.RISCV64.saveRegs, outS.reg r = s.reg r) ∧
      (∀ r ∈ stableRegisters ++ Crypto.Kzg.FrMul.RISCV64.saveRegs, outT.reg r = t.reg r) := by
  obtain ⟨es, os, ps, vs, rs, fs⟩ := standard_mul_restore hs
  obtain ⟨et, ot, pt, vt, rt, ft⟩ := standard_mul_restore ht
  have trace : es = et := ps.observations_eq.trans ((public_trace shared).trans pt.observations_eq.symm)
  subst et
  have left := standard_mul_caller_result hs vs rs
  have right := standard_mul_caller_result ht vt rt
  exact ⟨es, os, ot, ps, pt, left.1, right.1, left.2.1, right.2.1, left.2.2.1, right.2.2.1, fs, ft, left.2.2.2.2.1, right.2.2.2.2.1, left.2.2.2.2.2, right.2.2.2.2.2⟩

end Crypto.BlsG1Uncompress.RISCV64
