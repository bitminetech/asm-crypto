import Proofs.BlsFpPow.X86PublicSeed
import Proofs.BlsFpPow.X86PublicTable
import Proofs.BlsFpPow.X86PublicScan

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)

theorem table_start_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    tableStartEvents a.cpu = tableStartEvents b.cpu := by
  obtain ⟨_, pcS, _⟩ := seed_prefix_exact a
  obtain ⟨_, pcT, _⟩ := seed_prefix_exact b
  have left := (table_start_exact a).2.frame.active
  have right := (table_start_exact b).2.frame.active
  have initEvents : publicEvents tableInit (seeded a.cpu) = publicEvents tableInit (seeded b.cpu) := by
    apply pure_observe _ (by decide +kernel) (pcS.trans pcT.symm) left right
    intro i member state
    simp only [tableInit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  rw [tableStartEvents, tableStartEvents, seed_public same, initEvents]

private theorem table_start_count (s : Cpu) : (tableStartEvents s).length ≤ 60 := by
  simp only [tableStartEvents, seedEvents, oneSeedEvents, baseSeedEvents, List.length_append, observation_count]
  decide +kernel

theorem scan_started_public {base : Val} {a b : Invocation base} (same : SamePublic a b) {s t : Cpu}
    (left : TableAt a s 16) (right : TableAt b t 16) (codeS : loaded x86Instructions base s)
    (codeT : loaded x86Instructions base t) :
    ∃ outS outT events, events.length ≤ 961 ∧
      WrapperReplay base a.authority s events outS ∧ WrapperReplay base b.authority t events outT ∧
      ScanResult a s outS 96 ∧ ScanResult b t outT 96 := by
  obtain ⟨initS, frameS, pcS, idxS, memS⟩ := start_scan_exact a left codeS
  obtain ⟨initT, frameT, pcT, idxT, memT⟩ := start_scan_exact b right codeT
  have starts : publicEvents [setCounter 95#64] s = publicEvents [setCounter 95#64] t := by
    change [(s.rip, setCounter 95#64, [])] = [(t.rip, setCounter 95#64, [])]
    rw [left.pc.trans right.pc.symm]
  have sharedInit : WrapperReplay base b.authority t (publicEvents [setCounter 95#64] s) (beginScan t) :=
    starts.symm ▸ initT
  obtain ⟨outS, outT, _, size, pathS, pathT, resS, resT⟩ :=
    scan_leading_public same (beginScan s) (beginScan t) 95 (by decide) frameS frameT pcS pcT idxS idxT
      (initS.keeps_code a.wrapperRights codeS) (initT.keeps_code b.wrapperRights codeT)
  refine ⟨outS, outT, _, ?_, initS.append pathS, sharedInit.append pathT,
    ⟨resS.frame, resS.pc, resS.index, resS.digit, resS.memory.trans memS⟩,
    ⟨resT.frame, resT.pc, resT.index, resT.digit, resT.memory.trans memT⟩⟩
  rw [List.length_append, observation_count]
  simpa only [List.length_singleton, Nat.add_comm 1] using Nat.add_le_add_right size 1

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem table_and_scan_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    ∃ outS outT events, events.length ≤ 14 * (Crypto.BlsFpMul.X86_64.code.length + 8) + 1021 ∧
      Native base a.authority a.cpu events outS ∧ Native base b.authority b.cpu events outT ∧
      ScanResult a (precompute (tableStart a.cpu) base 14) outS 96 ∧
      ScanResult b (precompute (tableStart b.cpu) base 14) outT 96 ∧
      (∀ i : Fin 16, (slotWords a.cpu outS (digitSlot i)).value = tableValue a i.val) ∧
      (∀ i : Fin 16, (slotWords b.cpu outT (digitSlot i)).value = tableValue b i.val) := by
  obtain ⟨startS, atS⟩ := table_start_exact a
  obtain ⟨startT, atT⟩ := table_start_exact b
  have sharedStart : Native base b.authority b.cpu (tableStartEvents a.cpu) (tableStart b.cpu) :=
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
    have front := table_start_count a.cpu
    omega
  · intro i
    change (Crypto.BlsFpMul.X86_64.readLimbs outS.mem (slot a.cpu (digitSlot i)).base).value = _
    rw [resS.memory]
    exact doneS.entries i i.isLt
  · intro i
    change (Crypto.BlsFpMul.X86_64.readLimbs outT.mem (slot b.cpu (digitSlot i)).base).value = _
    rw [resT.memory]
    exact doneT.entries i i.isLt

end Crypto.BlsFpPow.X86_64
