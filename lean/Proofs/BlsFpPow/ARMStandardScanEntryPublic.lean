import Proofs.BlsFpPow.ARMStandardScanPublic
import Proofs.BlsFpPow.ARMStandardTablePublic
import Proofs.BlsFpPow.ARMStandardExponent
import Proofs.BlsFpPow.ARMScanStart

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFpPow.ARM64 (startScan begin_scan ScanResult EncodedExponent)

def scanEntry (s : State) := execute startScan s

theorem scan_enter_fields (s : State) :
    (scanEntry s).pc = s.pc + 4#64 ∧ (scanEntry s).sp = s.sp ∧ (scanEntry s).mem = s.mem ∧
      (scanEntry s).status = s.status ∧ (scanEntry s).readReg64 .x21 = BitVec.ofNat 64 95 ∧
      (scanEntry s).readReg64 .x19 = s.readReg64 .x19 ∧ (scanEntry s).readReg64 .x20 = s.readReg64 .x20 := by
  unfold scanEntry
  rw [begin_scan]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp [State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem scan_entry_paired {base : Word} {c d : Invocation base} {s t : State} {a b : EthLib.Cryptography.Bls.Fp}
    (left : TableAt c s a 16) (right : TableAt d t b 16)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) (address : (exponentArea c.cpu).base = (exponentArea d.cpu).base)
    (exponent : c.exponentWords.value = d.exponentWords.value) :
    ∃ outS outT events, events.length ≤ 769 ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      ScanResult base (scanEntry s) outS c.exponentWords.value 96 ∧
      ScanResult base (scanEntry t) outT d.exponentWords.value 96 := by
  have pcS : s.pc = base + BitVec.ofNat 64 148 := by simpa using left.pc
  have pcT : t.pc = base + BitVec.ofNat 64 148 := by simpa using right.pc
  obtain ⟨startPCs, spS, memS, statusS, iS, _, expS⟩ := scan_enter_fields s
  obtain ⟨startPCt, spT, memT, statusT, iT, _, expT⟩ := scan_enter_fields t
  have liveS := statusS.trans left.live
  have liveT := statusT.trans right.live
  have bytes : Checked 148 [startScan] := by decide +kernel
  obtain ⟨early, setupS, headS⟩ := wrapper_fragment bytes pcS codeS liveS
  obtain ⟨earlyT, setupT, headT⟩ := wrapper_fragment bytes pcT codeT liveT
  have sp := left.work.stack.trans ((congrArg (· - 912#64) stack).trans right.work.stack.symm)
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, fun _ h => (List.not_mem_nil h).elim⟩
  have trace := (replay_public setupS setupT known (by intro h; contradiction) (by decide +kernel)).1
  have startS : ScanStart base (scanEntry s) c.exponentWords.value ⟨95, by decide⟩ :=
    ⟨by rw [startPCs, pcS, BitVec.add_assoc]; rfl, liveS, headS.keeps_code codeS, iS,
      (exponent_available c left.work left.address).keep memS expS⟩
  have encodedT : EncodedExponent (scanEntry t) d.exponentWords.value :=
    (exponent_available d right.work right.address).keep memT expT
  have startT : ScanStart base (scanEntry t) c.exponentWords.value ⟨95, by decide⟩ :=
    ⟨by rw [startPCt, pcT, BitVec.add_assoc]; rfl, liveT, headT.keeps_code codeT, iT, exponent.symm ▸ encodedT⟩
  have samePtr := expS.trans (left.address.trans (address.trans (right.address.symm.trans expT.symm)))
  obtain ⟨outS, outT, late, count, tailS, tailT, scanS, scanT⟩ :=
    scan_paired 95 (by decide) startS startT (spS.trans (sp.trans spT.symm)) samePtr
  refine ⟨outS, outT, early ++ late, ?_, headS.append tailS, trace.symm ▸ headT.append tailT, scanS, exponent ▸ scanT⟩
  simp only [List.length_append, setupS.event_count, List.length_singleton]
  omega

end Crypto.BlsFpPow.ARM64.Standard
