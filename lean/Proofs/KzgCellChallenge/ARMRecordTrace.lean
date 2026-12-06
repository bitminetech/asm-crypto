import Proofs.KzgCellChallenge.ARMIndicesTrace
import Proofs.KzgCellChallenge.ARMPayloadTrace

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (Reg State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem record_body_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {s t : State} {i : Nat}
    (inA : i < a.args.entries.size) (inB : i < b.args.entries.size)
    (left : RecordReady a ⟨i, inA⟩ s) (right : RecordReady b ⟨i, inB⟩ t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (awakeS : s.status = .Running) (awakeT : t.status = .Running) :
    recordBodyEvents s = recordBodyEvents t := by
  let ixA : Fin a.args.entries.size := ⟨i, inA⟩
  let ixB : Fin b.args.entries.size := ⟨i, inB⟩
  have l := complete_record left
  have r := complete_record right
  have readyA := cell_start_ready left.view left.request ixA left.index left.cursor
  have readyB := cell_start_ready right.view right.request ixB right.index right.cursor
  have indicesA := index_addresses left.view left.request ixA left.index
  have indicesB := index_addresses right.view right.request ixB right.index
  have commIndex : indexAddress s 24#64 = indexAddress t 24#64 := by
    rw [indicesA.1, indicesB.1, same.commitmentIndices]
  have cellIndex : indexAddress s 32#64 = indexAddress t 32#64 := by
    rw [indicesA.2, indicesB.2, same.cellIndices]
  have output : s.readReg64 .x24 = t.readReg64 .x24 := by
    rw [left.cursor, right.cursor, recordDest, recordDest, recordOffset, recordOffset, same.work, same.commitmentCount]
  have head := record_head_public s t pc sp (left.request.trans (same.request.trans right.request.symm))
    output commIndex cellIndex readyA readyB
  have input : (afterIndices s).readReg64 .x9 = (afterIndices t).readReg64 .x9 := by
    rw [l.payloadSource, r.payloadSource, cellSource, cellSource, same.cells]
  have dest : (afterIndices s).readReg64 .x24 = (afterIndices t).readReg64 .x24 := by
    rw [l.payloadDest, r.payloadDest]
    simp only [payloadRegion, Crypto.HMACSHA256.regionSlice, Inputs.work, workspace, recordOffset,
      same.work, same.commitmentCount]
  have payload := payload_public (afterIndices s) (afterIndices t)
    (l.indicesPC.trans ((congrArg (· + 40#64) pc).trans r.indicesPC.symm))
    (l.indicesSP.trans (sp.trans r.indicesSP.symm)) input dest l.copyCount r.copyCount
    l.copyGrants r.copyGrants 128 (by decide)
  have atLoad : (afterPayload s).pc = (afterPayload t).pc :=
    l.payloadPC.trans ((congrArg (· + 56#64) pc).trans r.payloadPC.symm)
  have spLoad : (afterPayload s).sp = (afterPayload t).sp := l.payloadSP.trans (sp.trans r.payloadSP.symm)
  have publicRequest := l.proofRequest.trans (same.request.trans r.proofRequest.symm)
  have load := straight_public (image := image) (off := 248) (count := 3) (code := loadProof)
    (publicRegs := [.x20]) (exact_address_blocks image).2 (by cases image <;> decide +kernel)
    atLoad spLoad (by
      intro reg held
      have eq : reg = .x20 := by simpa using held
      subst reg
      exact publicRequest)
    (l.proofLoadStatus.trans awakeS) (r.proofLoadStatus.trans awakeT)
  have pointer : (afterProofLoad s).readReg64 .x9 = (afterProofLoad t).readReg64 .x9 := by
    rw [l.proofSource, r.proofSource, proofSource, proofSource, same.proofs]
  have target : (afterProofLoad s).readReg64 .x24 = (afterProofLoad t).readReg64 .x24 := by
    rw [l.proofDest, r.proofDest]
    simp only [proofRegion, Crypto.HMACSHA256.regionSlice, Inputs.work, workspace, recordOffset,
      same.work, same.commitmentCount]
  have tail := straight_public (image := image) (off := 260) (count := 9)
    (code := RecordFragment.ops .proofTail) (publicRegs := [.x9, .x24])
    (by cases image <;> decide +kernel) (by cases image <;> decide +kernel)
    (l.proofLoadPC.trans ((congrArg (· + 68#64) pc).trans r.proofLoadPC.symm))
    (l.proofLoadSP.trans (sp.trans r.proofLoadSP.symm)) (by
      intro x member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact pointer
      · exact target)
    (by rw [show runDecoded (RecordFragment.ops .proofTail) (afterProofLoad s) = afterRecord s by
      simp only [RecordFragment.ops, Crypto.Poly1305.ARM64.run_append]; rfl]; exact l.live.trans awakeS)
    (by rw [show runDecoded (RecordFragment.ops .proofTail) (afterProofLoad t) = afterRecord t by
      simp only [RecordFragment.ops, Crypto.Poly1305.ARM64.run_append]; rfl]; exact r.live.trans awakeT)
  simp only [recordBodyEvents, head, payload, load, tail]

theorem records_prefix {image : Image} {base : Word} {c : Invocation image base}
    {seed s : State} (initial : RecordLoop c seed 0 s) (n : Nat) (within : n ≤ c.args.entries.size) :
    RecordLoop c seed n (recordTurns s n) := by
  induction n with
  | zero => exact initial
  | succ n ih => exact records_step (ih (by omega)) (by omega)

theorem record_loop_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {seedA seedB s t : State}
    (startA : RecordLoop a seedA 0 s) (startB : RecordLoop b seedB 0 t)
    (passes : Nat) (within : passes ≤ a.args.entries.size) :
    recordLoopEvents s passes = recordLoopEvents t passes := by
  induction passes with
  | zero => rfl
  | succ n ih =>
    let first := recordTurns s n
    let second := recordTurns t n
    let l := runDecoded (test .cells) first
    let r := runDecoded (test .cells) second
    have inA : n < a.args.entries.size := by omega
    have inB : n < b.args.entries.size := by rw [← same.cellCount]; omega
    have beforeL := records_prefix startA n (by omega)
    have beforeR := records_prefix startB n (by omega)
    have pc : first.pc = second.pc := beforeL.pc.trans beforeR.pc.symm
    have sp : first.sp = second.sp := beforeL.stack.trans ((congrArg (· - 96#64) same.stack).trans beforeR.stack.symm)
    have nEq := beforeL.count.trans ((congrArg (BitVec.ofNat 64) same.cellCount).trans beforeR.count.symm)
    have guard := guard_public .cells first second pc sp (beforeL.index.trans beforeR.index.symm) nEq
    have testL := record_checked_guard beforeL (by omega)
    have testR := record_checked_guard beforeR (by omega)
    have lPC : l.pc = base + 192#64 := by
      rw [show l.pc = _ from testL.1, if_neg (by omega)]
    have rPC : r.pc = base + 192#64 := by
      rw [show r.pc = _ from testR.1, if_neg (by omega)]
    have lReady := record_guard_ready (i := ⟨n, inA⟩) beforeL
    have rReady := record_guard_ready (i := ⟨n, inB⟩) beforeR
    have body := record_body_public same inA inB lReady rReady (lPC.trans rPC.symm)
      (testL.2.2.2.1.trans (sp.trans testR.2.2.2.1.symm))
      (testL.2.2.2.2.trans beforeL.running) (testR.2.2.2.2.trans beforeR.running)
    change recordLoopEvents s n ++ decodedEvents (test .cells) first ++ recordBodyEvents l =
      recordLoopEvents t n ++ decodedEvents (test .cells) second ++ recordBodyEvents r
    rw [ih (by omega), guard, body]

end Crypto.Kzg.CellChallenge.ARM64
