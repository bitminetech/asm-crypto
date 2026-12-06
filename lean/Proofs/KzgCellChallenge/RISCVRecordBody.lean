import Proofs.KzgCellChallenge.RISCVRecords
import Proofs.KzgCellChallenge.RISCVPayloadPath

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset)
open Crypto.Poly1305.RISCV64 (Op Replay loaded CodeGrants)

def recordBodyOps : List Op :=
  (indexArgs false ++ endianCode (indexSite false)) ++
    (indexArgs true ++ endianCode (indexSite true)) ++
    (payloadArgs false ++ copyRounds (payloadWords false)) ++
    (payloadArgs true ++ copyRounds (payloadWords true))

def recordFinished (s : CPU) : CPU := payloadFinished true (payloadFinished false (bothIndices s))

structure RecordBodyResult {image : Image} {base : Addr} (c : Invocation image base)
    (i : Fin c.args.entries.size) (s : CPU) : Prop where
  view : MemoryView c (recordFinished s).mem
  pc : (recordFinished s).pc = base + 526#64
  cursor : (recordFinished s).reg 22#5 = recordDest c (i.val + 1)
  regs : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 14#5 → r ≠ 15#5 → r ≠ 22#5 →
    (recordFinished s).reg r = s.reg r
  bytes : ByteSpan (recordFinished s).mem (recordDest c i.val) (encodeEntry c.args.entries[i])
  payloadView : MemoryView c (payloadFinished false (bothIndices s)).mem
  payloadRequest : (payloadFinished false (bothIndices s)).reg 18#5 = c.request.base
  payloadIndex : (payloadFinished false (bothIndices s)).reg 23#5 = BitVec.ofNat 64 i.val
  payloadCursor : (payloadFinished false (bothIndices s)).reg 22#5 =
    c.cpu.reg 12#5 + BitVec.ofNat 64 (recordOffset c.args i.val + 2064)
  payloadPC : (payloadFinished false (bothIndices s)).pc = base + 492#64
  outside : ∀ p, ¬(regionSlice (c.args.work (c.cpu.reg 12#5)) (recordOffset c.args i.val) 2112).Contains p →
    (recordFinished s).mem.cells p = s.mem.cells p

attribute [local irreducible] copies payloadFinished

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem record_body {image : Image} {base : Addr} {c : Invocation image base}
    {i : Fin c.args.entries.size} {s : CPU} (ready : RecordArgs c i s)
    (pc : s.pc = base + 308#64) (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s) :
    ∃ events, Replay image.chunks base s recordBodyOps events (recordFinished s) ∧ RecordBodyResult c i s := by
  let a := indexPhase false s
  let b := bothIndices s
  let d := payloadFinished false b
  let out := recordFinished s
  let offset := recordOffset c.args i.val
  let work := c.args.work (c.cpu.reg 12#5)
  have first := index_phase ready false (fun impossible => Bool.noConfusion impossible)
  have second := index_phase first.next true (fun _ => first.scaled)
  have atA : a.pc = base + 386#64 := by
    rw [show a.pc = s.pc + 78#64 from first.length, pc, BitVec.add_assoc]
    rfl
  have atB : b.pc = base + 460#64 := by
    rw [show b.pc = a.pc + 74#64 from second.length, atA, BitVec.add_assoc]
    rfl
  have cursorB : b.reg 22#5 = c.cpu.reg 12#5 + BitVec.ofNat 64 (offset + 0) := second.next.dest
  obtain ⟨atrace, apath⟩ := index_phase_replay ready false (fun impossible => Bool.noConfusion impossible) pc code exec
  obtain ⟨acode, aexec⟩ := apath.keeps_code code exec
  obtain ⟨btrace, bpath⟩ := index_phase_replay first.next true (fun _ => first.scaled) atA acode aexec
  obtain ⟨bcode, bexec⟩ := bpath.keeps_code acode aexec
  obtain ⟨dtrace, dpath, body⟩ := payload_path second.next.view second.next.request i second.next.index false
    cursorB atB bcode bexec
  obtain ⟨dcode, dexec⟩ := dpath.keeps_code bcode bexec
  have request : d.reg 18#5 = c.request.base :=
    (body.register 18#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans second.next.request
  have index : d.reg 23#5 = BitVec.ofNat 64 i.val :=
    (body.register 23#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans second.next.index
  obtain ⟨etrace, epath, final⟩ := payload_path body.view request i index true body.dest body.pc dcode dexec
  have valid := c.geometry.valid work (List.mem_append_right _ (by simp [work, exclusive]))
  have fits : offset + 2112 ≤ work.bytes := by
    have inside := i.isLt
    change _ ≤ workExtent _ _
    unfold offset recordOffset workExtent inputExtent
    omega
  have inside (off width : Nat) (widthFits : off + width ≤ 2112) (p : Addr) :
      (regionSlice work (offset + off) width).Contains p → (regionSlice work offset 2112).Contains p :=
    regionSlice_subset _ _ _ _ _ valid (by omega) (by omega) fits p
  have width (n : Nat) : (eight n).size = 8 := by simp [eight, ByteArray.size]
  have firstA : ByteSpan a.mem (work.base + BitVec.ofNat 64 offset) (eight (recordIndex i false)) :=
    first.written.contents
  have secondB : ByteSpan b.mem (work.base + BitVec.ofNat 64 (offset + 8)) (eight (recordIndex i true)) :=
    second.written.contents
  have firstB := span_precedes_write work valid (offset := offset) (written := offset + 8) (width := 8)
    (by rw [width]) (by omega) second.outside firstA
  have firstD := span_precedes_write work valid (offset := offset) (written := offset + 16) (width := 2048)
    (by rw [width]; omega) (by omega) body.outside firstB
  have secondD := span_precedes_write work valid (offset := offset + 8) (written := offset + 16) (width := 2048)
    (by rw [width]) (by omega) body.outside secondB
  have firstE := span_precedes_write work valid (offset := offset) (written := offset + 2064) (width := 48)
    (by rw [width]; omega) (by omega) final.outside firstD
  have secondE := span_precedes_write work valid (offset := offset + 8) (written := offset + 2064) (width := 48)
    (by rw [width]; omega) (by omega) final.outside secondD
  have cellE := span_precedes_write work valid (offset := offset + 16) (written := offset + 2064) (width := 48)
    (by rw [payload_size]; change offset + 16 + 2048 ≤ offset + 2064; omega) (by omega) final.outside body.bytes
  have bodyBytes : ByteSpan out.mem (recordDest c i.val) (encodeEntry c.args.entries[i]) := by
    apply entry_bytes firstE
    · simpa only [recordDest, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add] using secondE
    · simpa only [payloadBytes, Bool.false_eq_true, if_false, recordDest, BitVec.add_assoc,
        ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add] using cellE
    · simpa only [payloadBytes, if_pos rfl, recordDest, BitVec.add_assoc,
        ← show BitVec.ofNat 64 2064 = 2064#64 from rfl, ← BitVec.ofNat_add] using final.bytes
  refine ⟨_, apath.append (bpath.append (dpath.append epath)), final.view, final.pc, ?_, ?_, bodyBytes,
    body.view, request, index, body.dest, body.pc, ?_⟩
  · rw [show out.reg 22#5 = _ from final.dest, recordDest]
    apply congrArg (fun n : Nat => c.cpu.reg 12#5 + BitVec.ofNat 64 n)
    unfold recordOffset
    change 72 + 48 * c.args.commitments.size + 2112 * i.val + 2112 = _
    omega
  · intro r h5 h6 h7 h14 h15 h22
    exact (final.register r h5 h6 h14 h15 h22).trans
      ((body.register r h5 h6 h14 h15 h22).trans
        ((index_phase_register true a r h5 h6 h7 h14).trans (index_phase_register false s r h5 h6 h7 h14)))
  · intro p away
    have part (off width : Nat) (room : off + width ≤ 2112) :
        ¬(regionSlice work (offset + off) width).Contains p := fun hit => away (inside off width room p hit)
    have aEq : a.mem.cells p = s.mem.cells p := first.outside p (part 0 8 (by decide))
    have bEq : b.mem.cells p = a.mem.cells p := second.outside p (part 8 8 (by decide))
    have avoidD : ¬(regionSlice work (payloadOffset c.args i.val false) (payloadStride false)).Contains p :=
      part 16 2048 (by decide)
    have avoidE : ¬(regionSlice work (payloadOffset c.args i.val true) (payloadStride true)).Contains p :=
      part 2064 48 (by decide)
    have dEq : (payloadFinished false (bothIndices s)).mem.cells p = (bothIndices s).mem.cells p :=
      body.outside p avoidD
    have eEq : (payloadFinished true (payloadFinished false (bothIndices s))).mem.cells p =
        (payloadFinished false (bothIndices s)).mem.cells p := final.outside p avoidE
    change (payloadFinished true (payloadFinished false (bothIndices s))).mem.cells p = s.mem.cells p
    exact eEq.trans (dEq.trans (bEq.trans aEq))

end Crypto.Kzg.CellChallenge.RISCV64
