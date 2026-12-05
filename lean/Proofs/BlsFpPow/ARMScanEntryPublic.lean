import Proofs.BlsFpPow.ARMScanStart
import Proofs.BlsFpPow.ARMScanPublic
import Proofs.BlsFpPow.ARMRunnerPublic

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)

private def scanEntry (s : State) := execute startScan s

private theorem scan_enter_fields (s : State) :
    (scanEntry s).pc = s.pc + 4#64 ∧ (scanEntry s).sp = s.sp ∧ (scanEntry s).mem = s.mem ∧
      (scanEntry s).status = s.status ∧ (scanEntry s).readReg64 .x21 = BitVec.ofNat 64 95 ∧
      (scanEntry s).readReg64 .x19 = s.readReg64 .x19 ∧ (scanEntry s).readReg64 .x20 = s.readReg64 .x20 := by
  unfold scanEntry
  rw [begin_scan]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp [State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21]

private theorem scanned_context {base : Word} {c : Invocation base} {s t : State} (table : TableAt c s 16)
    (scan : ScanResult base (scanEntry s) t c.exponentWords.value 96) : Scanned c t := by
  obtain ⟨_, sp, mem, status, _, dst, exp⟩ := scan_enter_fields s
  have memory := scan.memory.trans mem
  refine ⟨⟨scanEntry s, scan⟩, ⟨table.frame.working.move memory (scan.stack.trans sp), table.frame.saved.same memory,
    scan.status.trans (status.trans table.frame.active), scan.destination.trans (dst.trans table.frame.destination),
    scan.exponent.trans (exp.trans table.frame.exponent)⟩, ?_⟩
  intro i
  rw [memory]
  exact table.entries i i.isLt

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem scan_entry_paired {base : Word} {c d : Invocation base} {s t : State} (a : TableAt c s 16) (b : TableAt d t 16)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (shared : SharedEntry c d) :
    ∃ outS outT events, events.length ≤ 769 ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      Scanned c outS ∧ Scanned d outT := by
  have pcS : s.pc = base + BitVec.ofNat 64 148 := by simpa using a.pc
  have pcT : t.pc = base + BitVec.ofNat 64 148 := by simpa using b.pc
  obtain ⟨startPCs, spS, memS, statusS, iS, _, expS⟩ := scan_enter_fields s
  obtain ⟨startPCt, spT, memT, statusT, iT, _, expT⟩ := scan_enter_fields t
  have liveS := statusS.trans a.frame.active
  have liveT := statusT.trans b.frame.active
  have bytes : Checked 148 [startScan] := by decide +kernel
  obtain ⟨first, setupS, headS⟩ := wrapper_fragment bytes pcS codeS liveS
  obtain ⟨_, setupT, headT⟩ := wrapper_fragment bytes pcT codeT liveT
  have sp := a.frame.working.stack.trans ((congrArg (· - 912#64) shared.stack).trans b.frame.working.stack.symm)
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, fun _ h => (List.not_mem_nil h).elim⟩
  have trace := (replay_public setupS setupT known (by intro h; contradiction) (by decide +kernel)).1
  have startS : ScanStart base (scanEntry s) c.exponentWords.value ⟨95, by decide⟩ :=
    ⟨by rw [startPCs, pcS, BitVec.add_assoc]; rfl, liveS, headS.keeps_code codeS, iS,
      (exponent_available c a.frame).keep memS expS⟩
  have expTValue : EncodedExponent (scanEntry t) d.exponentWords.value :=
    (exponent_available d b.frame).keep memT expT
  have startT : ScanStart base (scanEntry t) c.exponentWords.value ⟨95, by decide⟩ :=
    ⟨by rw [startPCt, pcT, BitVec.add_assoc]; rfl, liveT, headT.keeps_code codeT, iT, shared.exponent.symm ▸ expTValue⟩
  have startSP := spS.trans (sp.trans spT.symm)
  have address := expS.trans (a.frame.exponent.trans (shared.exponentPointer.trans (b.frame.exponent.symm.trans expT.symm)))
  obtain ⟨outS, outT, last, scanCount, tailS, tailT, scanS, scanT⟩ := scan_paired 95 (by decide) startS startT startSP address
  have rightScan : ScanResult base (scanEntry t) outT d.exponentWords.value 96 := shared.exponent ▸ scanT
  refine ⟨outS, outT, first ++ last, ?_, headS.append tailS, trace.symm ▸ headT.append tailT,
    scanned_context a scanS, scanned_context b rightScan⟩
  simp only [List.length_append, setupS.event_count, List.length_singleton]
  omega

end Crypto.BlsFpPow.ARM64
