import Proofs.BlsFpPow.X86StandardPublicFront

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall
open X86
set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem table_and_scan_public {base : Val} {a b : Invocation false base} (same : SamePublic a b) :
    ∃ outS outT events, events.length ≤ 14 * (Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + 8) + 1021 ∧
      Native false base a.authority a.cpu events outS ∧ Native false base b.authority b.cpu events outT ∧
      ScanResult a (precompute (tableStart false a.cpu) base 14) outS 96 ∧
      ScanResult b (precompute (tableStart false b.cpu) base 14) outT 96 ∧
      (∀ i : Fin 16, (slotWords a.cpu outS (digitSlot i)).value = tableValue a i.val) ∧
      (∀ i : Fin 16, (slotWords b.cpu outT (digitSlot i)).value = tableValue b i.val) := by
  obtain ⟨startS, atS⟩ := table_start_exact a
  obtain ⟨startT, atT⟩ := table_start_exact b
  have sharedStart : Native false base b.authority b.cpu (tableStartEvents false a.cpu) (tableStart false b.cpu) :=
    (table_start_public same).symm ▸ startT
  obtain ⟨_, count, tableS, tableT, doneS, doneT⟩ := table_run_public same atS atT 14 (by decide)
    (startS.keeps_code a.wrapperRights a.image) (startT.keeps_code b.wrapperRights b.image)
    (startS.keeps_code a.productRights a.multiply) (startT.keeps_code b.productRights b.multiply)
  have beginS := startS.append tableS
  have beginT := sharedStart.append tableT
  obtain ⟨outS, outT, _, scanCount, scanS, scanT, resS, resT⟩ := scan_started_public same doneS doneT
    (beginS.keeps_code a.wrapperRights a.image) (beginT.keeps_code b.wrapperRights b.image)
  refine ⟨outS, outT, _, ?_, beginS.append (Native.ofWrapper scanS), beginT.append (Native.ofWrapper scanT),
    resS, resT, ?_, ?_⟩
  · rw [List.length_append, List.length_append, count]
    have front := table_start_count false a.cpu
    omega
  · intro i
    change (Crypto.BlsFpMul.X86_64.readLimbs outS.mem (slot a.cpu (digitSlot i)).base).value = _
    rw [resS.memory]
    exact doneS.entries i i.isLt
  · intro i
    change (Crypto.BlsFpMul.X86_64.readLimbs outT.mem (slot b.cpu (digitSlot i)).base).value = _
    rw [resT.memory]
    exact doneT.entries i i.isLt


end Crypto.BlsFpPow.X86_64.Standard.StandardCall
