import Proofs.BlsFpPow.RISCVStandardPublicSeed
import Proofs.BlsFpPow.RISCVStandardPublicScan
import Proofs.BlsFpPow.RISCVStandardScanStart

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute runCopy Copied)

open Crypto.RISCV64 (Addr CPU Access)

set_option maxRecDepth 17000 in
theorem table_scan_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) :
    ∃ startS startT outS outT events, events.length ≤ 14 * (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 8) + 1059 ∧
      Native base a.cpu events outS ∧ Native base b.cpu events outT ∧
      ScanResult a startS outS 96 ∧ ScanResult b startT outT 96 ∧
      (∀ j : Fin 16, (slotWords a.cpu outS (digitSlot j)).value = tableValue a j.val) ∧
      (∀ j : Fin 16, (slotWords b.cpu outT (digitSlot j)).value = tableValue b j.val) := by
  obtain ⟨s, t, _, seedCost, initS, initT, firstS, firstT⟩ := table_begin_public pub
  obtain ⟨_, buildCost, tableS, tableT, builtS, builtT⟩ :=
    table_loop_public pub firstS firstT (initS.keep_images a.images) (initT.keep_images b.images) 14 (by decide)
  have startS := initS.append tableS
  have startT := initT.append tableT
  obtain ⟨prepS, frameS, pcS, countS⟩ := scan_started a builtS (startS.keep_images a.images)
  obtain ⟨prepT, frameT, pcT, countT⟩ := scan_started b builtT (startT.keep_images b.images)
  have head : scanInit.accesses (tableSteps base s 14) = scanInit.accesses (tableSteps base t 14) := by
    rw [scan_init_fetch.access, scan_init_fetch.access, builtS.pc.trans builtT.pc.symm]
  have shared : Serial base (tableSteps base t 14) [scanInit.accesses (tableSteps base s 14)]
      (scanInit.step (tableSteps base t 14)) := (congrArg (fun x => [x]) head).symm ▸ prepT
  have beforeS := startS.append (Native.ofWrapper prepS)
  have beforeT := startT.append (Native.ofWrapper shared)
  obtain ⟨outS, outT, _, scanCost, runS, runT, foundS, foundT⟩ :=
    scan_leading_public pub _ _ 95 (by decide) frameS frameT pcS pcT countS countT
      (beforeS.keep_images a.images) (beforeT.keep_images b.images)
  refine ⟨_, _, outS, outT, _, ?_, beforeS.append (Native.ofWrapper runS), beforeT.append (Native.ofWrapper runT),
    foundS, foundT, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, seedCost, buildCost]
    omega
  · intro j
    unfold slotWords
    rw [foundS.memory, scan_init_fetch.memory]
    exact builtS.entry j j.isLt
  · intro j
    unfold slotWords
    rw [foundT.memory, scan_init_fetch.memory]
    exact builtT.entry j j.isLt

end Crypto.BlsFpPow.RISCV64.Standard
