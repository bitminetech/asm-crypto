import Proofs.Ed25519PublicKey.RISCV64PowerLoopPublicTrace
import Proofs.Ed25519PublicKey.RISCV64PowerSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64 (scalar)
open Crypto.X25519.Add (FieldElement)

private def powerEntryInputs : List Reg := [0, 2, 10, 11, 12]
private def powerEntryOutputs := (publicPath powerEntryCode powerEntryInputs).getD []
private theorem entryFlow : publicPath powerEntryCode powerEntryInputs = some powerEntryOutputs := by decide +kernel

private def outputInputs : List Reg := [0, 2, 8]
private def outputRegisters := (publicPath powerOutputCode outputInputs).getD []
private theorem outputFlow : publicPath powerOutputCode outputInputs = some outputRegisters := by decide +kernel

private def returnPrefix := powerReturnWithStatus.dropLast

private theorem entryPublic {s t : CPU} (known : PublicFlow powerEntryOutputs (powerEntered s) (powerEntered t)) :
    PowerLoopPublicMatch (powerEntered s) (powerEntered t) :=
  ⟨known.pc, known.regs 2#5 (by decide +kernel), known.regs 8#5 (by decide +kernel),
    known.regs 18#5 (by decide +kernel)⟩

private theorem outputPublic {s t : CPU} (same : PowerLoopPublicMatch (powerComputed s) (powerComputed t)) :
    PublicFlow outputInputs (powerComputed s) (powerComputed t) := by
  refine ⟨same.pc, ?_⟩
  intro r present
  simp only [outputInputs, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact same.stack
  · exact same.output

private theorem outputReturn {s t : CPU} (same : PublicFlow outputRegisters (powerCopied s) (powerCopied t)) :
    observePolyCode powerReturnWithStatus (powerCopied s) = observePolyCode powerReturnWithStatus (powerCopied t) := by
  have split : powerReturnWithStatus = returnPrefix ++ [scalar .ret 2] := by decide +kernel
  have subset : ∀ r : Reg, r ∈ [0, 2] → r ∈ outputRegisters := by decide +kernel
  rw [split]
  exact scalarReturn_observedPublic ⟨same.pc, fun r h => same.regs r (subset r h)⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem power_sailTracePublic_count {s t : CPU} {a b : BorrowScope} {baseS baseT : FieldElement}
    (ps : PowerPlacement s) (pt : PowerPlacement t)
    (ms : PowerReferenceInput (powerEntered s) baseS) (mt : PowerReferenceInput (powerEntered t) baseT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11, 12] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (powerReturned s) ∧
      BorrowedSailTrace b.protected t es (powerReturned t) ∧ es.length ≤ 255 * 8256 + 128 := by
  obtain ⟨_, entryS, entryT, entered, enterCount⟩ := borrowedSegment_matchedPublic_count ps.entry pt.entry rs rt
    (by decide +kernel) (by decide +kernel) powerEntry_decode entryFlow same
  obtain ⟨_, loopS, loopT, finished, loopCount⟩ := powerLoop_sailTracePublic_count
    (rs.preserved entryS.permissions) (rt.preserved entryT.permissions) (entryPublic entered)
    255 (by decide) ps.loop pt.loop ms mt
  have beforeS := entryS.append loopS
  have beforeT := entryT.append loopT
  obtain ⟨_, copyS, copyT, copied, copyCount⟩ := borrowedSegment_matchedPublic_count ps.output pt.output
    (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions)
    (by decide +kernel) (by decide +kernel) powerOutput_decode outputFlow (outputPublic finished)
  have allS := beforeS.append copyS
  have allT := beforeT.append copyT
  have restoreS := borrowedSegment_observed ps.ret (by decide +kernel) (by decide +kernel) powerReturn_decode
    (rs.preserved allS.permissions)
  have restoreT := borrowedSegment_observed pt.ret (by decide +kernel) (by decide +kernel) powerReturn_decode
    (rt.preserved allT.permissions)
  exact ⟨_, allS.append restoreS, allT.append ((outputReturn copied).symm ▸ restoreT),
    by
      have edge : powerEntryCode.length + powerOutputCode.length + powerReturnWithStatus.length ≤ 128 := by decide +kernel
      simp only [List.length_append, enterCount, copyCount, observePolyCode_length]
      omega⟩

set_option maxRecDepth 8192 in
theorem power_sailTracePublic {s t : CPU} {a b : BorrowScope} {baseS baseT : FieldElement}
    (ps : PowerPlacement s) (pt : PowerPlacement t)
    (ms : PowerReferenceInput (powerEntered s) baseS) (mt : PowerReferenceInput (powerEntered t) baseT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11, 12] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (powerReturned s) ∧
      BorrowedSailTrace b.protected t es (powerReturned t) := by
  obtain ⟨es, a', b', _⟩ := power_sailTracePublic_count ps pt ms mt rs rt same
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.RISCV64
