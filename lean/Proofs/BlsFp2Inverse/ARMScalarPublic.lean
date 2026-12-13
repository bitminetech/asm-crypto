import Proofs.BlsFp2Inverse.ARMScalarStage
import Proofs.BlsFp2Inverse.ARMInversePublic
import Proofs.BlsFpNeg.ARM64StandardActualTrace

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters)

private theorem negate_site (site : Site) (op : site.operation = .negate) : site = .imag := by
  cases site <;> simp [Site.operation] at op ⊢

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
theorem scalar_public {base : Address} {c d : Invocation base} {s t u v : State}
    (site : Site) (ordinary : site.operation ≠ .inverse)
    (same : SamePublic c.cpu d.cpu) (ptrS : Pointers c.cpu s) (ptrT : Pointers d.cpu t)
    (pcS : s.pc = base + BitVec.ofNat 64 (setupOffset site))
    (pcT : t.pc = base + BitVec.ofNat 64 (setupOffset site))
    {a b : List InstructionObservation}
    (left : ScalarTrace base site s u a) (right : ScalarTrace base site t v b) : a = b := by
  obtain ⟨leafS, walkS, rfl⟩ := left.exactTrace
  obtain ⟨leafT, walkT, rfl⟩ := right.exactTrace
  have addresses := same.layout
  have sp : s.sp = t.sp := by rw [ptrS.stack, ptrT.stack, addresses]
  have front := prefix_public site sp pcS pcT
  rw [front]
  congr 1
  have entryPC := (callee_pc site pcS).1.trans (callee_pc site pcT).1.symm
  have entrySP := (arguments_effect site s).stack.trans (sp.trans (arguments_effect site t).stack.symm)
  have entryLink := (callee_pc site pcS).2.trans (callee_pc site pcT).2.symm
  have binary (proof : site.operation = .multiply ∨ site.operation = .add) :
      PublicRegisters ([0, 1, 2, 30] : List (BitVec 5)) (entered site s) (entered site t) := by
    obtain ⟨ds, ls, rs⟩ := binary_registers ptrS site proof
    obtain ⟨dt, lt, rt⟩ := binary_registers ptrT site proof
    refine ⟨entryPC, entrySP, ?_⟩
    intro reg found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl
    · exact ls.trans (addresses ▸ lt.symm)
    · exact rs.trans (addresses ▸ rt.symm)
    · exact ds.trans (addresses ▸ dt.symm)
    · exact entryLink
  cases op : site.operation
  · rw [op] at walkS walkT
    exact Crypto.BlsFpMul.ARM64.StandardPublic.public_trace walkS walkT (binary (.inl op))
  · rw [op] at walkS walkT
    exact Crypto.BlsFpAdd.ARM64.Standard.public_trace walkS walkT (binary (.inr op))
  · exact False.elim (ordinary op)
  · have siteID := negate_site site op
    subst site
    obtain ⟨ds, argS⟩ := negate_registers ptrS
    obtain ⟨dt, argT⟩ := negate_registers ptrT
    apply Crypto.BlsFpNeg.ARM64.Standard.Actual.public_trace walkS walkT
    refine ⟨entryPC, entrySP, ?_⟩
    intro reg found
    change reg ∈ ([0, 1, 30] : List (BitVec 5)) at found
    simp only [List.mem_cons,
      List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl
    · exact argS.trans (addresses ▸ argT.symm)
    · exact ds.trans (addresses ▸ dt.symm)
    · exact entryLink

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
theorem scalar_trace_bound {base : Address} {site : Site} {s out : State}
    {events : List InstructionObservation} (run : ScalarTrace base site s out events) : events.length ≤ 460 := by
  obtain ⟨leaf, replay, rfl⟩ := run.exactTrace
  rw [List.length_append, replay.event_count]
  cases site <;>
    simp [prefixTrace, arguments, Site.arguments, scalarCode, Site.operation,
      Crypto.HMACSHA256.ARM64.decodedEvents] <;> decide +kernel

end Crypto.BlsFp2Inverse.ARM64
