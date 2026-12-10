import Proofs.BlsFpPow.X86StandardScanStart
import Proofs.BlsFpPow.X86StandardTableStep

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86

theorem table_and_scan {base : Val} (c : Invocation false base) :
    ∃ out events, Native false base c.authority c.cpu events out ∧
      ScanResult c (precompute (tableStart false c.cpu) base 14) out 96 ∧
      (∀ i : Fin 16, (slotWords c.cpu out (digitSlot i)).value = tableValue c i.val) := by
  obtain ⟨_, before, table⟩ := table_start c
  obtain ⟨_, buildTable, full⟩ := table_run c table 14 (by decide)
    (before.keeps_code c.wrapperRights c.image) (before.keeps_code c.productRights c.multiply)
  have front := before.append buildTable
  obtain ⟨out, _, scan, result⟩ := scan_from_table c full (front.keeps_code c.wrapperRights c.image)
  refine ⟨out, _, front.append (Native.ofWrapper scan), result, ?_⟩
  intro i
  change (Crypto.BlsFpMul.X86_64.readLimbs out.mem (slot c.cpu (digitSlot i)).base).value = _
  rw [result.memory]
  exact full.entries i i.isLt

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
