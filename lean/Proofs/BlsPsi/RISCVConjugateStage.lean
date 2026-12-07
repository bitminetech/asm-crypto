import Proofs.BlsPsi.RISCVMulResult
import Proofs.BlsPsi.ARMCoordinateInputs

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsFp12Conjugate (copyWords copied_outside copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy source target copyLoop)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords fieldRegion)
open Crypto.BlsFp2Mul (read_field_agree read_field_written)
open Crypto.BlsPsi2 (readCoordinate coefficientNeg)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsPsi.ARM64 (copy_fields conjugate_reduced)

def coordinateRegs : List Reg := [2,3,4,9,18,19,20]
def CoordinateKept (s t : CPU) : Prop := ∀ r ∈ coordinateRegs, t.reg r = s.reg r

theorem copy_loop_keeps (s : CPU) (n : Nat) : CoordinateKept s (runCopy s n) := by
  induction n with
  | zero => intro r _; rfl
  | succ n ih =>
    intro r member
    have step : (runDecoded copyLoop (runCopy s n)).reg r = (runCopy s n).reg r := by
      apply run_keeps_register
      simp only [coordinateRegs,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    exact step.trans (ih r member)

theorem real_copy_keeps (s : CPU) (y : Bool) : CoordinateKept s (realCopied y s) := by
  intro r member
  apply (copy_loop_keeps (realReady y s) 6 r member).trans
  apply run_keeps_register
  simp only [coordinateRegs,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases y <;> decide +kernel

private theorem neg_packet_keeps (s : CPU) (y : Bool) : CoordinateKept s (runDecoded (negPacket y) s) := by
  intro r member
  apply run_keeps_register
  simp only [coordinateRegs,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases y <;> decide +kernel

theorem neg_body_keeps {base : Addr} {s : CPU} (a : NegEntry base s) : CoordinateKept s (negated s) := by
  intro r member
  apply (neg_effect a).kept
  simp only [coordinateRegs,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def copyDone (y : Bool) (s : CPU) := realCopied y s
def negChild (y : Bool) (s : CPU) := runDecoded (negPacket y) (copyDone y s)

structure ConjugateReady {base : Addr} (c : Invocation base) (y : Bool) (s : CPU) : Prop where
  pc : s.pc = base+BitVec.ofNat 64 (copySetupOffset y)
  sp : s.reg 2 = c.cpu.reg 2-400#64
  reduced : BlsFp6Mul.reduced (readCoordinate s.mem (workCoordinate c.cpu y).base)
  ctx : Context c s

def memoryWordsAt (t : CPU) := Crypto.BlsFpNeg.RISCV64.memoryWords t (t.reg 11)

structure ConjugateData {base : Addr} (c : Invocation base) (y : Bool) (s mid child : CPU) : Prop where
  copy : Replay riscvInstructions base s (realCopyTrace y s) mid
  dispatch : Replay riscvInstructions base mid
    (observations (negPacket y) mid) child
  coordinates : NegCoordinates c y child
  admitted : NegEntry (Child.negX.base base) child
  ctx : Context c child
  registers : CoordinateKept s child
  outside : ∀ p, ¬(copyTemporary c.cpu).Contains p → child.mem.cells p = s.mem.cells p
  real : readWords child.mem (copyTemporary c.cpu).base =
    readWords s.mem (workCoordinate c.cpu y).base
  imaginary : memoryWordsAt child = readWords s.mem ((workCoordinate c.cpu y).base+48#64)


abbrev ConjugateEntry {base : Addr} (c : Invocation base) (y : Bool) (s : CPU) : Prop :=
  ConjugateData c y s (copyDone y s) (negChild y s)

theorem work_base {base : Addr} {c : Invocation base} {s : CPU} (y : Bool)
    (sp : s.reg 2 = c.cpu.reg 2-400#64) :
    (workCoordinate c.cpu y).base = s.reg 2+coordinateOffset y := by
  rw [sp]
  cases y
  · change c.cpu.reg 2-2048#64+1648#64 = c.cpu.reg 2-400#64+0#64
    bv_omega
  · change c.cpu.reg 2-2048#64+1744#64 = c.cpu.reg 2-400#64+96#64
    bv_omega

theorem temp_base {base : Addr} {c : Invocation base} {s : CPU} (sp : s.reg 2 = c.cpu.reg 2-400#64) :
    (copyTemporary c.cpu).base = s.reg 2+192#64 := by
  rw [sp]
  change c.cpu.reg 2-2048#64+1840#64 = c.cpu.reg 2-400#64+192#64
  bv_omega

theorem imaginary_base {base : Addr} (c : Invocation base) (y : Bool) :
    (negInput c.cpu y).base = (workCoordinate c.cpu y).base+48#64 := by
  cases y <;> change _ + _ = (_ : Addr) + _ + _ <;> rw [BitVec.add_assoc] <;> rfl

theorem imaginary_valid {base : Addr} (c : Invocation base) (y : Bool) :
    (negInput c.cpu y).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change (1696 + if y then 96 else 0)+48 ≤ 2048; cases y <;> decide)

theorem copy_temp_valid {base : Addr} (c : Invocation base) : (copyTemporary c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1840+48 ≤ 2048; decide)

private theorem copied_values {base : Addr} (c : Invocation base) (y : Bool) (s child : CPU)
    (sourceReg : child.reg 11 = (negInput c.cpu y).base)
    (memory : child.mem = copyWords s.mem (copyTemporary c.cpu).base (workCoordinate c.cpu y).base 6) :
    (∀ p, ¬(copyTemporary c.cpu).Contains p → child.mem.cells p = s.mem.cells p) ∧
      readWords child.mem (copyTemporary c.cpu).base = readWords s.mem (workCoordinate c.cpu y).base ∧
      memoryWordsAt child = readWords s.mem ((workCoordinate c.cpu y).base+48#64) := by
  have kept (p : Addr) (outside : ¬(copyTemporary c.cpu).Contains p) : child.mem.cells p = s.mem.cells p := by
    rw [memory]
    have shape : (copiedRegion (copyTemporary c.cpu).base 6).Valid := copy_temp_valid c
    exact copied_outside _ _ _ _ shape p outside
  have real : readWords child.mem (copyTemporary c.cpu).base = readWords s.mem (workCoordinate c.cpu y).base := by
    rw [memory,copy_fields,read_field_written]
  have sep : (negInput c.cpu y).Disjoint (copyTemporary c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by cases y <;> decide) (by change 1840+48 ≤ 2048; decide)
  have sameWords : readWords child.mem (negInput c.cpu y).base = readWords s.mem (negInput c.cpu y).base :=
    read_field_agree _ (imaginary_valid c y) (fun p h => kept p (fun clash => sep p ⟨h,clash⟩))
  have imag : memoryWordsAt child = readWords s.mem ((workCoordinate c.cpu y).base+48#64) := by
    change readWords child.mem (child.reg 11) = _
    rw [sourceReg,sameWords,imaginary_base]
  exact ⟨kept,real,imag⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency true in
theorem conjugate_entry {base : Addr} {c : Invocation base} {s : CPU} {y : Bool}
    (r : ConjugateReady c y s) : ConjugateEntry c y s := by
  let mid := copyDone y s
  let child := negChild y s
  let args := copy_arguments y s
  have rights := copy_rights y r.sp
  have pc : mid.pc = base+BitVec.ofNat 64 (negOffset y) := by
    have loop := BlsFp2Mul.RISCV64.copy_six (realReady y s) args.count
      rights.targetValid rights.sourceValid (.inr rights.disjoint) 6 (by decide)
    change (runCopy (realReady y s) 6).pc = _
    rw [loop.pc,if_pos rfl]
    change (runDecoded (copyArgs y) s).pc + 18#64 = _
    rw [args.pc,r.pc,BitVec.add_assoc,BitVec.add_assoc]
    cases y <;> rfl
  have copy := real_copy_replay y r.ctx r.pc rights
  have dispatch := negate_dispatch y (r.ctx.advance copy) pc
  have regs : CoordinateKept s mid := real_copy_keeps s y
  have stack : mid.reg 2 = c.cpu.reg 2-400#64 := (regs 2 (by decide)).trans r.sp
  have geometry := neg_coordinates y pc stack
  have before := negate_at_child y pc
  have mem : child.mem = mid.mem := before.mem.trans (negate_arguments mid y).2.2.2.1
  have targetBase := temp_base (c := c) r.sp
  have workBase := work_base (c := c) y r.sp
  have apartCopy : (copiedRegion (s.reg 2+192#64) 6).Disjoint (copiedRegion (s.reg 2+coordinateOffset y) 6) :=
    args.target ▸ args.source ▸ rights.disjoint
  have copyEffect := real_copied y s (args.target ▸ rights.targetValid) (args.source ▸ rights.sourceValid) apartCopy
  have memory : child.mem = copyWords s.mem (copyTemporary c.cpu).base (workCoordinate c.cpu y).base 6 := by
    rw [show child.mem = _ from mem,show mid.mem = _ from copyEffect.memory,← workBase,← targetBase]
  obtain ⟨kept,real,imag⟩ := copied_values c y s child geometry.source memory
  have ctx : Context c child := (r.ctx.advance copy).advance dispatch
  have canonical : (memoryWordsAt child).value < BlsFpNeg.modulus := by
    rw [imag]
    exact r.reduced.2
  have admitted : NegEntry (Child.negX.base base) child := neg_admission geometry ctx canonical
  have keptRegs : CoordinateKept s child :=
    fun reg member => (neg_packet_keeps mid y reg member).trans (regs reg member)
  change ConjugateData c y s mid child
  exact ConjugateData.mk (c := c) (y := y) (s := s) (mid := mid) (child := child)
    copy dispatch geometry admitted ctx keptRegs kept real imag

end Crypto.BlsPsi.RISCV64
