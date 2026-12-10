import Proofs.BlsFpPow.RISCVStandardPublicBasics

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute runCopy Copied examine examine_effect exponentAddress)

open Crypto.RISCV64 (CPU Addr Access)

set_option maxRecDepth 16000 in
theorem digit_inspection_public (site : DigitSite) {s t : CPU} (i : Fin 96)
    (idxS : s.reg 19 = BitVec.ofNat 64 i.val) (idxT : t.reg 19 = BitVec.ofNat 64 i.val)
    (pc : s.pc = t.pc) (ptr : s.reg 18 = t.reg 18) :
    observations site.inspection s = observations site.inspection t := by
  let beforeS := execute wordIndex s
  let beforeT := execute wordIndex t
  let head := wordIndex ++ [wordLoad]
  have indexed := fetch_linear_public wordIndex pc index_linear
  have ⟨addressS, _, _⟩ := index_fields s i idxS
  have ⟨addressT, _, _⟩ := index_fields t i idxT
  have load : wordLoad.accesses beforeS = wordLoad.accesses beforeT := by
    change [Access.fetch beforeS.pc 4, Access.read (beforeS.reg 5#5 + 0#64) .double] =
      [Access.fetch beforeT.pc 4, Access.read (beforeT.reg 5#5 + 0#64) .double]
    rw [indexed.2, addressS, addressT, exponentAddress, exponentAddress, ptr]
  have prefixEvents : observations head s = observations head t := by
    unfold head
    rw [observations_append, observations_append, indexed.1]
    change observations wordIndex t ++ [wordLoad.accesses beforeS] =
      observations wordIndex t ++ [wordLoad.accesses beforeT]
    rw [load]
  have position : (execute head s).pc = (execute head t).pc := by
    change beforeS.pc + 4#64 = beforeT.pc + 4#64
    rw [indexed.2]
  have shape : site.inspection = head ++ (lowDigit ++ [site.branch]) := by
    rw [DigitSite.inspection, examine_parts, List.append_assoc]
  have after := fetch_last_public lowDigit site.branch position digit_linear site.branch_fetch
  rw [shape, observations_append head _ s, observations_append head _ t, prefixEvents, after]

end Crypto.BlsFpPow.RISCV64.Standard
