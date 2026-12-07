import Proofs.BlsPsi.RISCVThroughCoordinates
import Proofs.BlsPsi.RISCVNormalizedCandidate
import Proofs.BlsPsi.RISCVSelectAdmission
import Proofs.BlsPsi.RISCVSavedWords
import Proofs.BlsPsi.RISCVFinish
import Proofs.BlsPsi.NormalizationValue

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.BlsPsi2 (readCoordinate readState coordinateArea coordinate_inside)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)

structure TailResult {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  point : readState s.mem (resultArea c.cpu).base = reference (originalPoint c.cpu)
  status : s.reg 10 = 0#64
  ret : s.pc = c.cpu.reg 1
  stack : s.reg 2 = c.cpu.reg 2
  regs : ∀ i : Fin 13, s.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : s.reg 3 = c.cpu.reg 3 ∧ s.reg 4 = c.cpu.reg 4
  memory : ∀ p, ¬(frame c.cpu).Contains p → ¬(resultArea c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p

def selectStart (s : CPU) := runDecoded selectArguments (normalizedCPU s)
def afterSelect (s : CPU) := selectionMany (selectStart s) 36

def tailTrace (s : CPU) : List (List Access) :=
  let a := normalizedCPU s
  let q := selectStart s
  let r := afterSelect s
  normalizeTrace s ++ observations selectArguments a ++
    selectionSchedule q.pc (q.reg 13) (q.reg 14) (q.reg 15) 36 ++
    (observations statusPacket r ++ observations epilogue (withStatus r))

private theorem scratch_state {base : Addr} (c : Invocation base) :
    (BlsPsi2.stateArea (scratch c.cpu).base).Valid :=
  Crypto.HMACSHA256.regionSlice_valid _ _ _ (frame_valid c) (by change 1648+288 ≤ 2048; decide)

private theorem normalized_frame {base : Addr} {c : Invocation base} {s : CPU} (n : NormalizedCandidate c s) :
    (normalizedCPU s).mem = normalizedMemory s.mem (scratch c.cpu).base (oneArea base).base := by
  rw [n.high,n.low,normalizedMemory]
  change writeWords (BlsFp12Conjugate.copyWords s.mem ((frame c.cpu).base+1840#64) (oneArea base).base 6)
    ((frame c.cpu).base+1888#64) (fun _ => 0#64) 6 =
    writeWords (BlsFp12Conjugate.copyWords s.mem ((frame c.cpu).base+1648#64+192#64) (oneArea base).base 6)
    ((frame c.cpu).base+1648#64+240#64) (fun _ => 0#64) 6
  simp only [BitVec.add_assoc]
  rfl

private theorem normalization_preserves {m out : Arm64.Memory} {candidate one : Addr}
    (valid : (BlsPsi2.stateArea candidate).Valid) (memory : out = normalizedMemory m candidate one)
    (p : Addr) (away : ¬(BlsPsi2.stateArea candidate).Contains p) :
    out.cells p = m.cells p := by
  rw [memory]
  exact normalized_outside (one := one) valid p (fun h => away (coordinate_inside valid 2 p h))

private theorem selection_memory {base : Addr} {c : Invocation base} {a q r : CPU}
    (e : SelectionEntry c q (finite c.cpu)) (selected : Selected q r (finite c.cpu) 36)
    (same : q.mem = a.mem) :
    r.mem = writeWords a.mem (resultArea c.cpu).base
      (fun i => a.mem.read64 ((if finite c.cpu then (scratch c.cpu).base else (pointArea c.cpu).base) +
        BitVec.ofNat 64 (8 * i))) 36 := by
  rw [selected.memory]
  unfold pickWord
  rw [e.result,e.new,e.old,same]

private theorem selected_point {base : Addr} {c : Invocation base} {source out : Arm64.Memory}
    (memory : out = writeWords source (resultArea c.cpu).base
      (fun i => source.read64 ((if finite c.cpu then (scratch c.cpu).base else (pointArea c.cpu).base) +
        BitVec.ofNat 64 (8 * i))) 36)
    (old : ∀ p, (pointArea c.cpu).Contains p → source.cells p = c.cpu.mem.cells p)
    (x : readCoordinate source (coordinateArea (scratch c.cpu).base 0).base =
      ARM64.candidateTarget false (originalPoint c.cpu))
    (y : readCoordinate source (coordinateArea (scratch c.cpu).base 1).base =
      ARM64.candidateTarget true (originalPoint c.cpu))
    (z : readCoordinate source (coordinateArea (scratch c.cpu).base 2).base = (BlsPsi2.montgomeryOne,0)) :
    readState out (resultArea c.cpu).base = reference (originalPoint c.cpu) := by
  rw [memory]
  exact selection_value (original := c.cpu.mem) (current := source) (p := (pointArea c.cpu).base)
    (candidate := (scratch c.cpu).base) (dst := (resultArea c.cpu).base) c.point.extent c.canonical old x y z

private theorem status_memory (s : CPU) : (withStatus s).mem = s.mem := by
  rw [status_form]
  rfl

private theorem status_platform (s : CPU) (reg : Reg) (h : reg = 3 ∨ reg = 4) :
    (withStatus s).reg reg = s.reg reg := by
  rcases h with rfl|rfl <;>
    exact Crypto.AES128CTR.RISCV64.run_keeps_register statusPacket s _ (by decide +kernel)

private theorem tail_result {base : Addr} {c : Invocation base} {selected final : CPU}
    (returned : Restored c.cpu (withStatus selected) final)
    (status : final.reg 10 = 0#64)
    (computed : readState selected.mem (resultArea c.cpu).base = reference (originalPoint c.cpu))
    (kept : ∀ reg : Reg, reg = 3 ∨ reg = 4 → selected.reg reg = c.cpu.reg reg)
    (retained : ∀ p, ¬(frame c.cpu).Contains p → ¬(resultArea c.cpu).Contains p →
      selected.mem.cells p = c.cpu.mem.cells p) :
    TailResult c final := by
  have memory := returned.memory.trans (status_memory selected)
  refine ⟨?_,status,returned.pc,returned.sp,returned.keep,
    ⟨returned.platform.1.trans ((status_platform selected 3 (.inl rfl)).trans (kept 3 (.inl rfl))),
     returned.platform.2.trans ((status_platform selected 4 (.inr rfl)).trans (kept 4 (.inr rfl)))⟩,?_⟩
  · exact (congrArg (fun m : Arm64.Memory => readState m (resultArea c.cpu).base) memory).trans computed
  · intro p away out
    exact (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans (retained p away out)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem complete_tail {base : Addr} {c : Invocation base} {s : CPU} (b : ThroughCoordinates c s) :
    Native c s (tailTrace s) (finishedCPU (afterSelect s)) ∧ TailResult c (finishedCPU (afterSelect s)) := by
  let a := normalizedCPU s
  let q := selectStart s
  let r := afterSelect s
  have n : NormalizedCandidate c s := normalized_candidate b.context b.pc b.sp
  have prep : BeforeSelect c a (finite c.cpu) :=
    ⟨n.pc,(n.kept 2 (by decide)).trans b.sp,(n.kept 9 (by decide)).trans b.out,
      (n.kept 18 (by decide)).trans b.point,(n.kept 20 (by decide)).trans b.mask,n.context⟩
  obtain ⟨setup,entered⟩ := selection_entry prep
  let e : SelectionEntry c q (finite c.cpu) := entered
  have rights := selection_rights e
  have selected : Selected q r (finite c.cpu) 36 := many_selected q rights _ e.mask e.count 36 (by decide)
  have loop := many_replay (finite c.cpu) e.pc (selection_text e) rights e.mask e.count 36 (by decide)
  have qm : q.mem = a.mem := (select_arguments a).memory
  have rPC : r.pc = base+262#64 := selected.pc.trans (by rw [if_pos rfl,e.pc,BitVec.add_assoc]; rfl)
  have selectedMemory := selection_memory e selected qm
  have rm (p : Addr) (away : ¬(resultArea c.cpu).Contains p) : r.mem.cells p = a.mem.cells p := by
    exact (congrArg (fun m : Arm64.Memory => m.cells p) selectedMemory).trans
      (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.result.extent p away))
  have captured : a.mem = normalizedMemory s.mem (scratch c.cpu).base (oneArea base).base := normalized_frame n
  have norm (p : Addr) (away : ¬(scratch c.cpu).Contains p) : a.mem.cells p = s.mem.cells p :=
    normalization_preserves (scratch_state c) captured p away
  have retained (p : Addr) (outside : ¬(frame c.cpu).Contains p) (out : ¬(resultArea c.cpu).Contains p) :
      r.mem.cells p = c.cpu.mem.cells p :=
    (rm p out).trans ((norm p (fun h => outside (scratch_inside c p h))).trans (b.outside p outside))
  have words : StackWords c.cpu r := by
    refine preserve_words c (affine_entry_words c) ?_
    intro p h
    have room : (scratch c.cpu).Disjoint (saved c.cpu) :=
      regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1936+104 ≤ 2048; decide)
    have frame : (frame c.cpu).Contains p := Crypto.HMACSHA256.regionSlice_inside _ _ _ (frame_valid c)
      (by change 1936+104 ≤ 2048; decide) p h
    exact (rm p (fun k => c.resultStack p ⟨k,frame⟩)).trans
      ((norm p (fun k => room p ⟨k,h⟩)).trans (b.keptSaved p h))
  have tailCtx := e.context.advance loop
  obtain ⟨exit,ret,status⟩ := finish tailCtx rPC (selected.stack.trans e.stack) words
  have path : Native c s (tailTrace s) (finishedCPU r) := by
    simpa only [tailTrace,List.append_assoc] using Native.append (.wrapper b.context n.path)
      (.append (.wrapper n.context setup) (.append (.wrapper e.context loop) (.wrapper tailCtx exit)))
  let p := (pointArea c.cpu).base
  let scratchPtr := (scratch c.cpu).base
  have axis (y : Bool) : (workCoordinate c.cpu y).base = (coordinateArea scratchPtr (if y then 1 else 0)).base := by
    cases y
    · change (frame c.cpu).base+1648#64 = (frame c.cpu).base+1648#64+0#64
      rw [BitVec.add_zero]
    · change (frame c.cpu).base+1744#64 = (frame c.cpu).base+1648#64+96#64
      rw [BitVec.add_assoc]; rfl
  have old (address : Addr) (h : (BlsPsi2.stateArea p).Contains address) :
      a.mem.cells address = c.cpu.mem.cells address := by
    have away : ¬(frame c.cpu).Contains address := fun w => c.pointStack address ⟨h,w⟩
    exact (norm address (fun w => away (scratch_inside c address w))).trans (b.outside address away)
  have one : (readWords s.mem (oneArea base).base).value = BlsPsi2.montgomeryOne := by
    have fixed : readWords s.mem (oneArea base).base = readWords c.cpu.mem (oneArea base).base :=
      read_field_agree _ c.oneInput.extent (fun p h => b.context.constant p (.inr (.inl h)))
    exact (congrArg BlsFpNeg.Words.value fixed).trans c.oneValue
  have sameAxis (i : Fin 3) (xy : i ≠ 2) :
      readCoordinate a.mem (coordinateArea scratchPtr i).base =
      readCoordinate s.mem (coordinateArea scratchPtr i).base := by
    exact (congrArg (fun m : Arm64.Memory => readCoordinate m (coordinateArea scratchPtr i).base)
      captured).trans (normalized_axis (scratch_state c) i xy)
  have x : readCoordinate a.mem (coordinateArea scratchPtr 0).base = ARM64.candidateTarget false (originalPoint c.cpu) :=
    (sameAxis 0 (by decide)).trans
      ((congrArg (readCoordinate s.mem) (axis false).symm).trans (b.coefficients false))
  have y : readCoordinate a.mem (coordinateArea scratchPtr 1).base = ARM64.candidateTarget true (originalPoint c.cpu) :=
    (sameAxis 1 (by decide)).trans
      ((congrArg (readCoordinate s.mem) (axis true).symm).trans (b.coefficients true))
  have z : readCoordinate a.mem (coordinateArea scratchPtr 2).base = (BlsPsi2.montgomeryOne,0) :=
    (congrArg (fun m : Arm64.Memory => readCoordinate m (coordinateArea scratchPtr 2).base)
      captured).trans (normalized_z (scratch_state c) one)
  have computed := selected_point (c := c) selectedMemory old x y z
  have kept (reg : Reg) (h : reg = 3 ∨ reg = 4) : r.reg reg = c.cpu.reg reg :=
    (wrapper_platform loop e.context reg h).trans ((wrapper_platform setup n.context reg h).trans
      ((wrapper_platform n.path b.context reg h).trans (by rcases h with rfl|rfl; exact b.platform.1; exact b.platform.2)))
  have returned : Restored c.cpu (withStatus r) (finishedCPU r) := ret
  have code : (finishedCPU r).reg 10 = 0#64 := status
  have value : readState r.mem (resultArea c.cpu).base = reference (originalPoint c.cpu) := computed
  have answer : TailResult c (finishedCPU r) :=
    tail_result (c := c) (selected := r) (final := finishedCPU r) returned code value kept retained
  exact And.intro path answer

end Crypto.BlsPsi.RISCV64
