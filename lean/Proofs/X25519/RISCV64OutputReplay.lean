import Proofs.X25519.RISCV64OutcomeTrace
import Proofs.X25519.RISCV64FieldReplay
import Proofs.RISCV64.RegionPermissions

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access InRegion)
open Crypto.Poly1305.RISCV64 (execute observations)

private theorem output_grants (s : CPU) (aligned : (s.reg 18).toNat % 8 = 0)
    (writable : s.mem.canWrite (s.reg 18) 32 = true) :
    accessGrants (commitOutput.map extend) s := by
  have write (off : Nat) (fits : off + 8 ≤ 32) (multiple : off % 8 = 0) :
      (Access.write (s.reg 18 + BitVec.ofNat 64 off) .double).permitted s.mem = true :=
    InRegion.permitted_write ⟨off, fits, multiple, rfl⟩ aligned writable
  have w0 := write 0 (by decide) (by decide)
  have w8 := write 8 (by decide) (by decide)
  have w16 := write 16 (by decide) (by decide)
  have w24 := write 24 (by decide) (by decide)
  simp (config := {decide := true}) [commitOutput, extend, accessGrants,
    Crypto.X25519.Invert.RISCV64.Op.accesses, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write,
    Crypto.RISCV64.Access.permitted, Arm64.Memory.canWrite, Arm64.Memory.write64] at w0 w8 w16 w24 ⊢
  exact ⟨w0, w8, w16, w24⟩

private theorem extended_run (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    run (ops.map extend) s = execute ops s := by
  rw [run, List.foldl_map]
  rfl

private theorem extended_trace (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    symbolicTrace (ops.map extend) s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => exact congrArg (List.cons (i.accesses s)) (ih (i.step s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem native_outcome {base : Addr} {s : CPU} (pc : s.pc = base + 616#64)
    (even : base.toNat % 2 = 0) (images : NativeImages base s) (aligned : (s.reg 18).toNat % 8 = 0)
    (write : s.mem.canWrite (s.reg 18) 32 = true) :
    NativePath base s (outputEvents s) (finishOutput s) := by
  let test := execute computeProbe s
  let next := skipOutput.step test
  have pure : accessGrants (computeProbe.map extend) s := by exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  have testRun := top_fragment (ops := computeProbe.map extend) (by decide +kernel) pc
    (images.grants .top even) pure
  rw [extended_run, extended_trace] at testRun
  obtain ⟨_, _, destination, _, _, memory, position⟩ := computeProbe_effect s
  have atBranch : test.pc = base + 630#64 := by
    rw [show test.pc = _ from position, pc, BitVec.add_assoc]
    rfl
  have jump := top_fragment (ops := [extend skipOutput]) (by decide +kernel) atBranch
    ((testRun.images images).grants .top even) (by exact ⟨rfl, trivial⟩)
  have through : NativePath base s (observations computeProbe s ++ [skipOutput.accesses test]) next :=
    testRun.append jump
  change NativePath base s
    ((observations computeProbe s ++ [skipOutput.accesses test]) ++
       (if test.reg 5 = 0#64 then [] else observations commitOutput next))
    (if test.reg 5 = 0#64 then next else execute commitOutput next)
  by_cases zero : test.reg 5 = 0#64
  · simpa only [if_pos zero, List.append_nil] using through
  · rw [if_neg zero, if_neg zero]
    have after : next = {test with pc := test.pc + 4} := by
      unfold next
      rw [skipOutput_effect, if_neg zero]
    have commit : next.pc = base + 634#64 := by
      rw [after]
      change test.pc + 4#64 = _
      rw [atBranch, BitVec.add_assoc]
      rfl
    have dst : next.reg 18 = s.reg 18 := by rw [after]; exact destination
    have mem : next.mem = s.mem := by rw [after]; exact memory
    have writes := top_fragment (ops := commitOutput.map extend) (by decide +kernel) commit
      ((through.images images).grants .top even)
      (output_grants next (by rwa [dst]) (by rwa [dst, mem]))
    rw [extended_run, extended_trace] at writes
    exact through.append writes

end Crypto.X25519.Ladder.RISCV64
