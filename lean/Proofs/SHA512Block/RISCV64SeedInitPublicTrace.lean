import Proofs.SHA512Block.RISCV64SeedInitCall
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath public_path)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.SHA512.RISCV64 (startCode middleCode endCode pool start_effect code_parts rvRun)
open Crypto.SHA512 (rvOps)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_observed observePolyCode observePolyCode_length observePoly_eq observeAppend)

private def initTail := middleCode ++ endCode
private def initRegs : List Reg := [0, 1, 5, 10]

private theorem initTraceObserved {s t : CPU} (same : PublicFlow [0, 1, 10] s t) :
    observePolyCode rvOps s = observePolyCode rvOps t := by
  have shape : rvOps = startCode ++ initTail := by rw [code_parts, initTail, List.append_assoc]
  have start (u : CPU) : observePolyCode startCode u = [[Access.fetch u.pc 4], [.fetch (u.pc + 4#64) 4]] := rfl
  have hs := start_effect s
  have ht := start_effect t
  have mid : PublicFlow initRegs (execute startCode s) (execute startCode t) := by
    rw [hs, ht]
    refine ⟨congrArg (· + 8#64) same.pc, ?_⟩
    intro r h
    simp only [initRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simpa (config := {decide := true}) [Crypto.RISCV64.reg_put] using same.regs 1#5 (by decide)
    · simp [pool, same.pc]
    · simpa (config := {decide := true}) [Crypto.RISCV64.reg_put] using same.regs 10#5 (by decide)
  have flow : (publicPath initTail initRegs).isSome = true := by decide +kernel
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp flow
  obtain ⟨observed, _⟩ := public_path checked mid
  have sameStart : observePolyCode startCode s = observePolyCode startCode t := by rw [start, start, same.pc]
  have sameTail := (observePoly_eq initTail (execute startCode s)).trans
    (observed.trans (observePoly_eq initTail (execute startCode t)).symm)
  rw [shape, observeAppend, observeAppend, sameStart, sameTail]

set_option maxRecDepth 8192 in
theorem seedInitCall_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : SegmentAccess Crypto.SHA512SeedImage.RISCV64.init rvOps s (rvRun s))
    (pt : SegmentAccess Crypto.SHA512SeedImage.RISCV64.init rvOps t (rvRun t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow [0, 1, 10] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (rvRun s) ∧ BorrowedSailTrace b.protected t es (rvRun t) ∧ es.length ≤ 128 := by
  rw [seedInit_image] at ps pt
  have ranS := borrowedSegment_observed ps (by decide +kernel) (by decide +kernel) seedInit_decode rs
  have ranT := borrowedSegment_observed pt (by decide +kernel) (by decide +kernel) seedInit_decode rt
  refine ⟨_, ranS, (initTraceObserved same).symm ▸ ranT, ?_⟩
  rw [Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
  decide +kernel

set_option maxRecDepth 8192 in
theorem seedInitCall_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : SegmentAccess Crypto.SHA512SeedImage.RISCV64.init rvOps s (rvRun s))
    (pt : SegmentAccess Crypto.SHA512SeedImage.RISCV64.init rvOps t (rvRun t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow [0, 1, 10] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (rvRun s) ∧ BorrowedSailTrace b.protected t es (rvRun t) := by
  obtain ⟨es, a, b, _⟩ := seedInitCall_sailTracePublic_count ps pt rs rt same
  exact ⟨es, a, b⟩

end Crypto.SHA512Block.RISCV64
