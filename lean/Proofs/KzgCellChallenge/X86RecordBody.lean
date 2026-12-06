import Proofs.KzgCellChallenge.X86IndexPath
import Proofs.KzgCellChallenge.X86PayloadRun
import Proofs.KzgCellChallenge.RecordEncoding

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset)

structure RecordArgs {image : Image} {base : Val} (c : Invocation image base)
    (i : Fin c.args.entries.size) (s : Cpu) : Prop where
  view : View c s.mem
  request : s.regs.get .rbp = c.request.base
  index : s.regs.get .r15 = BitVec.ofNat 64 i.val
  dest : s.regs.get .rdi = recordDest c i.val
  live : s.ms = none
  df : s.flags.df = false

def afterIndices (s : Cpu) := indexState true (indexState false s)

def recordBodyEvents (s cellsDone : Cpu) :=
  eventsFor (writeIndex false) s ++ eventsFor (writeIndex true) (indexState false s) ++
    payloadEvents false (afterIndices s) ++ payloadEvents true cellsDone

structure RecordBody {image : Image} {base : Val} (c : Invocation image base)
    (i : Fin c.args.entries.size) (s out : Cpu) : Prop where
  view : View c out.mem
  pc : out.rip = base + 253#64
  dest : out.regs.get .rdi = recordDest c (i.val + 1)
  regs : ∀ r : GPR, r ≠ .rax → r ≠ .rsi → r ≠ .rdi → r ≠ .rcx →
    out.regs.get r = s.regs.get r
  live : out.ms = none
  df : out.flags.df = false
  bytes : ByteSpan (byteView out.mem) (recordDest c i.val) (encodeEntry c.args.entries[i])
  outside : ∀ p, ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) (recordOffset c.args i.val) 2112).Contains p →
    out.mem.read p = s.mem.read p

private theorem index_keep (cell : Bool) (s : Cpu) (r : GPR) (nsi : r ≠ .rsi) (nax : r ≠ .rax) :
    (indexState cell s).regs.get r = s.regs.get r := by
  simp [indexState, Regs.get_set_ne, Ne.symm nsi, Ne.symm nax]

theorem index_state {image : Image} {base : Val} {c : Invocation image base}
    {i : Fin c.args.entries.size} {s : Cpu} (ready : RecordArgs c i s) (cell : Bool)
    (view : View c (indexState cell s).mem) : RecordArgs c i (indexState cell s) :=
  ⟨view, (index_keep cell s _ (by decide) (by decide)).trans ready.request,
    (index_keep cell s _ (by decide) (by decide)).trans ready.index,
    (index_keep cell s _ (by decide) (by decide)).trans ready.dest, ready.live, ready.df⟩

private theorem byte_cells (m n : Mem) (p : Val) (same : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by
  simpa [byteView, Arm64.Memory.ofFn, same]

attribute [local irreducible] payloadDone payloadCopied Crypto.HMACSHA256.X86_64.copySteps

theorem record_body {image : Image} {base : Val} {c : Invocation image base}
    {i : Fin c.args.entries.size} {s : Cpu} (ready : RecordArgs c i s)
    (pc : s.rip = base + 187#64) (code : loaded (chunks image) base s) :
    ∃ out events, LinkedReplay (family image base) c.authority s events out ∧ RecordBody c i s out ∧
      ∃ cellsDone, PayloadDone c i false (afterIndices s) cellsDone ∧ events = recordBodyEvents s cellsDone := by
  let a := indexState false s
  let b := afterIndices s
  let offset := recordOffset c.args i.val
  let work := c.args.work (c.cpu.regs.get .rdx)
  obtain ⟨aTrace, pathA, writtenA, shapeA⟩ :=
    index_path ready.view ready.request i ready.index false ready.dest pc ready.live code
  have goesA : a.rip = base + 201#64 := by
    change s.rip + 14#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have argsA := index_state ready false writtenA.view
  obtain ⟨bt, pathB, writtenB, shapeB⟩ := index_path argsA.view argsA.request i argsA.index true argsA.dest goesA argsA.live
    (pathA.keeps_code c.wrapper_authority code)
  have goesB : b.rip = base + 216#64 := by
    change a.rip + 15#64 = _
    rw [goesA, BitVec.add_assoc]; rfl
  have argsB := index_state argsA true writtenB.view
  have cursorB : b.regs.get .rdi = c.cpu.regs.get .rdx + BitVec.ofNat 64 (offset + 0) := argsB.dest
  have headPath := pathA.append pathB
  obtain ⟨d, dt, pathD, writtenD, shapeD⟩ := run_payload argsB.view argsB.request i argsB.index false cursorB
    goesB argsB.live argsB.df (headPath.keeps_code c.wrapper_authority code)
  have rq : d.regs.get .rbp = c.request.base :=
    (writtenD.reg .rbp (by decide) (by decide) (by decide)).trans argsB.request
  have ix : d.regs.get .r15 = BitVec.ofNat 64 i.val :=
    (writtenD.reg .r15 (by decide) (by decide) (by decide)).trans argsB.index
  have prior := headPath.append pathD
  obtain ⟨out, et, pathE, writtenE, shapeE⟩ := run_payload writtenD.view rq i ix true
    writtenD.dest writtenD.pc writtenD.live writtenD.df (prior.keeps_code c.wrapper_authority code)
  have valid := c.geometry.valid work (List.mem_append_right _ (by simp [work, exclusive]))
  have room : offset + 2112 ≤ work.bytes := by
    have := i.isLt
    change _ ≤ workExtent _ _
    unfold offset recordOffset workExtent inputExtent
    omega
  have inside (o width : Nat) (fits : o + width ≤ 2112) (p : Val) :
      (regionSlice work (offset + o) width).Contains p → (regionSlice work offset 2112).Contains p :=
    regionSlice_subset _ _ _ _ _ valid (by omega) (by omega) room p
  have width (n : Nat) : (eight n).size = 8 := by simp [eight, ByteArray.size]
  have firstA : ByteSpan (byteView a.mem) (work.base + BitVec.ofNat 64 offset) (eight (indexValue i false)) :=
    writtenA.bytes
  have secondB : ByteSpan (byteView b.mem) (work.base + BitVec.ofNat 64 (offset + 8)) (eight (indexValue i true)) :=
    writtenB.bytes
  have stableB (p : Val) (away : ¬(regionSlice work (offset + 8) 8).Contains p) :
      (byteView b.mem).cells p = (byteView a.mem).cells p := byte_cells _ _ _ (writtenB.outside p away)
  have stableD (p : Val) (away : ¬(regionSlice work (offset + 16) 2048).Contains p) :
      (byteView d.mem).cells p = (byteView b.mem).cells p := byte_cells _ _ _ (writtenD.outside p away)
  have stableE (p : Val) (away : ¬(regionSlice work (offset + 2064) 48).Contains p) :
      (byteView out.mem).cells p = (byteView d.mem).cells p := byte_cells _ _ _ (writtenE.outside p away)
  have firstB := span_precedes_write work valid (offset := offset) (written := offset + 8) (width := 8)
    (by rw [width]) (by omega) stableB firstA
  have firstD := span_precedes_write work valid (offset := offset) (written := offset + 16) (width := 2048)
    (by rw [width]; omega) (by omega) stableD firstB
  have secondD := span_precedes_write work valid (offset := offset + 8) (written := offset + 16) (width := 2048)
    (by rw [width]) (by omega) stableD secondB
  have firstE := span_precedes_write work valid (offset := offset) (written := offset + 2064) (width := 48)
    (by rw [width]; omega) (by omega) stableE firstD
  have secondE := span_precedes_write work valid (offset := offset + 8) (written := offset + 2064) (width := 48)
    (by rw [width]; omega) (by omega) stableE secondD
  have evaluations := span_precedes_write work valid (offset := offset + 16) (written := offset + 2064) (width := 48)
    (by rw [payload_size]; change offset + 16 + 2048 ≤ offset + 2064; omega) (by omega) stableE writtenD.bytes
  have encoded : ByteSpan (byteView out.mem) (recordDest c i.val) (encodeEntry c.args.entries[i]) := by
    apply entry_bytes firstE
    · simpa only [recordDest, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add] using secondE
    · simpa only [payloadBytes, Bool.false_eq_true, if_false, recordDest, BitVec.add_assoc,
        ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add] using evaluations
    · simpa only [payloadBytes, if_pos rfl, recordDest, BitVec.add_assoc,
        ← show BitVec.ofNat 64 2064 = 2064#64 from rfl, ← BitVec.ofNat_add] using writtenE.bytes
  refine ⟨out, _, prior.append pathE, ⟨writtenE.view, writtenE.pc, ?_, ?_, writtenE.live, writtenE.df, encoded, ?_⟩, ?_⟩
  · rw [show out.regs.get .rdi = _ from writtenE.dest, recordDest]
    apply congrArg (fun n : Nat => c.cpu.regs.get .rdx + BitVec.ofNat 64 n)
    unfold recordOffset
    change 72 + 48 * c.args.commitments.size + 2112 * i.val + 2112 = _
    omega
  · intro r nax nsi ndi ncx
    have eEq : out.regs.get r = d.regs.get r := writtenE.reg r nsi ndi ncx
    have dEq : d.regs.get r = b.regs.get r := writtenD.reg r nsi ndi ncx
    exact eEq.trans (dEq.trans ((index_keep true a r nsi nax).trans (index_keep false s r nsi nax)))
  · intro p away
    have part (o width : Nat) (room : o + width ≤ 2112) :
        ¬(regionSlice work (offset + o) width).Contains p := fun hit => away (inside o width room p hit)
    have eEq : out.mem.read p = d.mem.read p := writtenE.outside p (part 2064 48 (by decide))
    have dEq : d.mem.read p = b.mem.read p := writtenD.outside p (part 16 2048 (by decide))
    have bEq : b.mem.read p = a.mem.read p := writtenB.outside p (part 8 8 (by decide))
    have aEq : a.mem.read p = s.mem.read p := writtenA.outside p (part 0 8 (by decide))
    exact eEq.trans (dEq.trans (bEq.trans aEq))

  · refine ⟨d, writtenD, ?_⟩
    unfold recordBodyEvents
    rw [shapeA, shapeB, shapeD, shapeE]
    rfl

end Crypto.Kzg.CellChallenge.X86_64
