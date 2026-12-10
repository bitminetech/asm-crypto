import Proofs.BlsFpPow.X86StandardPublicScan
import Proofs.BlsFpPow.X86StandardPublicSeed
import Proofs.BlsFpPow.X86StandardPublicTable
import Proofs.BlsFpPow.X86ADXPublicTable

namespace Crypto.BlsFpPow.X86_64.Standard
open X86
open Crypto.BlsFpPow.X86_64 (tableInit setCounter)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)

theorem table_start_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b) :
    tableStartEvents accelerated a.cpu = tableStartEvents accelerated b.cpu := by
  obtain ⟨_, pcS, _⟩ := seed_prefix_exact a
  obtain ⟨_, pcT, _⟩ := seed_prefix_exact b
  have left := (table_start_exact a).2.frame.active
  have right := (table_start_exact b).2.frame.active
  have initEvents : publicEvents tableInit (seeded accelerated a.cpu) = publicEvents tableInit (seeded accelerated b.cpu) := by
    apply pure_observe _ (by decide +kernel) (pcS.trans pcT.symm) left right
    intro i member state
    simp only [tableInit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  rw [tableStartEvents, tableStartEvents, seed_public same, initEvents]

theorem table_start_count (accelerated : Bool) (s : Cpu) : (tableStartEvents accelerated s).length ≤ 60 := by
  simp only [tableStartEvents, seedEvents, oneSeedEvents, baseSeedEvents, List.length_append, observation_count]
  cases accelerated <;> decide +kernel

theorem scan_started_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b) {s t : Cpu}
    (left : TableAt a s 16) (right : TableAt b t 16) (codeS : loaded (instructions accelerated) base s)
    (codeT : loaded (instructions accelerated) base t) :
    ∃ outS outT events, events.length ≤ 961 ∧
      WrapperReplay accelerated base a.authority s events outS ∧ WrapperReplay accelerated base b.authority t events outT ∧
      ScanResult a s outS 96 ∧ ScanResult b t outT 96 := by
  obtain ⟨initS, frameS, pcS, idxS, memS⟩ := start_scan_exact a left codeS
  obtain ⟨initT, frameT, pcT, idxT, memT⟩ := start_scan_exact b right codeT
  have starts : publicEvents [setCounter 95#64] s = publicEvents [setCounter 95#64] t := by
    change [(s.rip, setCounter 95#64, [])] = [(t.rip, setCounter 95#64, [])]
    rw [left.pc.trans right.pc.symm]
  have sharedInit : WrapperReplay accelerated base b.authority t (publicEvents [setCounter 95#64] s) (beginScan t) :=
    starts.symm ▸ initT
  obtain ⟨outS, outT, _, size, pathS, pathT, resS, resT⟩ :=
    scan_leading_public same (beginScan s) (beginScan t) 95 (by decide) frameS frameT pcS pcT idxS idxT
      (initS.keeps_code a.wrapperRights codeS) (initT.keeps_code b.wrapperRights codeT)
  refine ⟨outS, outT, _, ?_, initS.append pathS, sharedInit.append pathT,
    ⟨resS.frame, resS.pc, resS.index, resS.digit, resS.memory.trans memS⟩,
    ⟨resT.frame, resT.pc, resT.index, resT.digit, resT.memory.trans memT⟩⟩
  rw [List.length_append, observation_count]
  simpa only [List.length_singleton, Nat.add_comm 1] using Nat.add_le_add_right size 1


end Crypto.BlsFpPow.X86_64.Standard
