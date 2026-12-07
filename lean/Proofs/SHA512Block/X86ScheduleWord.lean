import Models.SHA512BlocksImage
import Proofs.SHA512Block.X86Code
import Proofs.SHA512Block.X86EightRounds
import Proofs.X86_64.TracePaths

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (DataState project ScalarForm ScalarLeaf linear linear_pc)
open Crypto.Reference.SHA512Block (Word smallSigma0 smallSigma1)

def scheduleEA (off : Word) : Ea := {base := some .rsp, index := some .rbp, scale := .s8, disp := off}
def scheduleCursor (s : Cpu) := (scheduleEA 0#64).addr s s.rip
def scheduleRead (s : Cpu) (behind : Word) := s.mem.readSize .q (scheduleCursor s - behind)

def loadSchedule (r : GPR) (back : Word) : Instr :=
  ⟨.mov .q (.reg r) (.mem (scheduleEA (-back))), if back = 0 then 4 else 5⟩

private def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
private def ror (dst : GPR) (count : BitVec 8) : Instr :=
  ⟨.rot .ror .q (.reg dst) (.imm8 count), if count = 1 then 3 else 4⟩
private def shr (dst : GPR) (count : BitVec 8) : Instr := ⟨.shift .shr .q (.reg dst) (.imm8 count), 4⟩
private def binary (op : BinKind) (dst src : GPR) : Instr := ⟨.bin op .q (.reg dst) (.reg src), 3⟩

def scheduleLate : List Instr :=
  [loadSchedule .rax 16#64, move .rdx .rax, ror .rdx 19#8, move .rbx .rax, ror .rbx 61#8,
    binary .xor .rdx .rbx, shr .rax 6#8, binary .xor .rdx .rax]

def scheduleEarly : List Instr :=
  [loadSchedule .rax 120#64, move .rcx .rax, ror .rcx 1#8, move .rbx .rax, ror .rbx 8#8,
    binary .xor .rcx .rbx, shr .rax 7#8, binary .xor .rcx .rax]

def scheduleWrite : List Instr :=
  [binary .add .rdx .rcx, ⟨.bin .add .q (.reg .rdx) (.mem (scheduleEA (-56#64))), 5⟩,
    ⟨.bin .add .q (.reg .rdx) (.mem (scheduleEA (-128#64))), 5⟩,
    ⟨.mov .q (.mem (scheduleEA 0#64)) (.reg .rdx), 4⟩]

def scheduleWordCode := scheduleLate ++ scheduleEarly ++ scheduleWrite

def scheduleWordImage := (Crypto.SHA512Blocks.Image.X86_64.drop 18).take 20

theorem scheduleWord_decodes : scheduleWordImage.mapM decodeChunk = some scheduleWordCode := by decide +kernel


inductive ScheduleOp where
  | core (op : RoundOp) (len : Nat)
  | load (dst : GPR) (distance : Word)
  | shift (dst : GPR) (count : BitVec 8)
  | save (src : GPR)

def ScheduleOp.instr : ScheduleOp → Instr
  | .core op len => ⟨op.instr, len⟩
  | .load dst distance => loadSchedule dst distance
  | .shift dst count => shr dst count
  | .save src => ⟨.mov .q (.mem (scheduleEA 0#64)) (.reg src), 4⟩

def addr (s : DataState) : Word := s.regs.get .rsp + s.regs.get .rbp * 8

def ScheduleOp.eval (i : ScheduleOp) (s : DataState) : DataState :=
  match i with
  | .core op _ => op.eval s
  | .load dst distance => putWord s dst (s.mem.readSize .q (addr s - distance))
  | .shift dst count => putWord s dst (s.regs.get dst >>> (Flags.shiftCount .q count))
  | .save src => {s with mem := s.mem.writeSize .q (addr s) (s.regs.get src)}

def ScheduleOp.valid : ScheduleOp → Bool
  | .core op _ => op.supported
  | _ => true

theorem scheduleStep (i : ScheduleOp) (s : Cpu) (live : s.ms = none) (valid : i.valid = true) :
    let out := step i.instr s
    project out = i.eval (project s) ∧ out.ms = none := by
  cases i with
  | core op len => exact round_step op s len live valid
  | load dst distance | save dst =>
    simp [ScheduleOp.instr, ScheduleOp.eval, loadSchedule, scheduleEA, addr, putWord, project,
      X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem,
      Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q,
      Value.trunc_q, Ea.addr, Ea.offset, Scale.toVal, BitVec.sub_eq_add_neg]
  | shift dst count =>
    simp [ScheduleOp.instr, ScheduleOp.eval, shr, putWord, project, X86.step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Value.writeView_q, Value.trunc_q]
    split <;> simp_all

def evalSchedule (code : List ScheduleOp) (s : DataState) : DataState :=
  code.foldl (fun now op => op.eval now) s

private theorem scheduleBlock (code : List ScheduleOp) (s : Cpu) (live : s.ms = none)
    (valid : code.all ScheduleOp.valid = true) :
    let out := run (code.map ScheduleOp.instr) s
    project out = evalSchedule code (project s) ∧ out.ms = none := by
  induction code generalizing s with
  | nil => exact ⟨rfl, live⟩
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at valid
    have first := scheduleStep op s live valid.1
    have wanted := ih (step op.instr s) first.2 valid.2
    exact ⟨wanted.1.trans (congrArg (evalSchedule rest) first.1), wanted.2⟩

def sigmaOps (dst : GPR) (distance : Word) (a b sh : BitVec 8) : List ScheduleOp :=
  [.load .rax distance, .core (.move dst .rax) 3, .core (.rotate dst a) (if a = 1 then 3 else 4),
    .core (.move .rbx .rax) 3, .core (.rotate .rbx b) (if b = 1 then 3 else 4),
    .core (.binary .xor dst .rbx) 3, .shift .rax sh, .core (.binary .xor dst .rax) 3]

def lateOps := sigmaOps .rdx 16#64 19#8 61#8 6#8
def earlyOps := sigmaOps .rcx 120#64 1#8 8#8 7#8
def writeOps : List ScheduleOp :=
  [.core (.binary .add .rdx .rcx) 3, .core (.addIndexed .rdx .rsp (-56#64)) 5,
    .core (.addIndexed .rdx .rsp (-128#64)) 5, .save .rdx]

private theorem lateProjection (s : DataState) :
    let out := evalSchedule lateOps s
    out.regs.get .rdx = smallSigma1 (s.mem.readSize .q (addr s - 16#64)) ∧
      out.mem = s.mem ∧ addr out = addr s := by
  simp (config := {decide := true}) [evalSchedule, lateOps, sigmaOps, ScheduleOp.eval, RoundOp.eval,
    putWord, Regs.get_set_same, Regs.get_set_ne, Flags.shiftCount, Size.bits, smallSigma1, addr]

private theorem earlyProjection (s : DataState) :
    let out := evalSchedule earlyOps s
    out.regs.get .rcx = smallSigma0 (s.mem.readSize .q (addr s - 120#64)) ∧
      out.mem = s.mem ∧ addr out = addr s ∧ out.regs.get .rdx = s.regs.get .rdx := by
  simp (config := {decide := true}) [evalSchedule, earlyOps, sigmaOps, ScheduleOp.eval, RoundOp.eval,
    putWord, Regs.get_set_same, Regs.get_set_ne, Flags.shiftCount, Size.bits, smallSigma0, addr]

private theorem writeProjection (s : DataState) :
    (evalSchedule writeOps s).mem = s.mem.writeSize .q (addr s)
      (s.regs.get .rdx + s.regs.get .rcx + s.mem.readSize .q (addr s - 56#64) +
        s.mem.readSize .q (addr s - 128#64)) := by
  simp (config := {decide := true}) [evalSchedule, writeOps, ScheduleOp.eval, RoundOp.eval, addr,
    putWord, indexedWord, Regs.get_set_same, Regs.get_set_ne, BitVec.sub_eq_add_neg]

private theorem orderWords (a b c d : Word) : a + b + c + d = a + c + b + d := by ac_rfl

theorem scheduleWord_effect (s : Cpu) (live : s.ms = none) :
    let out := run scheduleWordCode s
    out.mem = s.mem.writeSize .q (scheduleCursor s)
      (smallSigma1 (scheduleRead s 16#64) + scheduleRead s 56#64 +
        smallSigma0 (scheduleRead s 120#64) + scheduleRead s 128#64) ∧ out.ms = none := by
  let code := lateOps ++ earlyOps ++ writeOps
  have same : code.map ScheduleOp.instr = scheduleWordCode := by decide +kernel
  have forms : code.all ScheduleOp.valid = true := by decide +kernel
  have machine := scheduleBlock code s live forms
  have ran := machine.1
  rw [same] at ran
  refine ⟨?_, by simpa only [same] using machine.2⟩
  change (project (run scheduleWordCode s)).mem = _
  rw [ran]
  have splitCode (a b : List ScheduleOp) (t : DataState) :
      evalSchedule (a ++ b) t = evalSchedule b (evalSchedule a t) := by simp [evalSchedule, List.foldl_append]
  simp only [code, splitCode, writeProjection]
  have first := lateProjection (project s)
  have second := earlyProjection (evalSchedule lateOps (project s))
  rw [second.2.1, second.2.2.1, first.2.1, first.2.2, second.2.2.2, second.1, first.1,
    first.2.1, first.2.2]
  change s.mem.writeSize .q (addr (project s)) _ = _
  have address : addr (project s) = scheduleCursor s := by
    simp [addr, project, scheduleCursor, scheduleEA, Ea.addr, Ea.offset, Scale.toVal]
  rw [address]
  exact congrArg (s.mem.writeSize .q (scheduleCursor s)) (orderWords _ _ _ _)

theorem scheduleOpForm (op : ScheduleOp) : ScalarLeaf op.instr := by
  cases op with
  | load dst distance => exact ⟨.mov .q (.reg dst) (.mem (scheduleEA (-distance))), rfl⟩
  | save src => exact ⟨.mov .q (.mem (scheduleEA 0#64)) (.reg src), rfl⟩
  | shift dst count => exact ⟨.shr .q (.reg dst) count, rfl⟩
  | core i len =>
    cases i with
    | move d r => exact ⟨.mov .q (.reg d) (.reg r), rfl⟩
    | binary kind d r => exact ⟨.bin kind .q (.reg d) (.reg r), rfl⟩
    | addIndexed d b off =>
      exact ⟨.bin .add .q (.reg d) (.mem {base := some b, index := some .rbp, scale := .s8, disp := off}), rfl⟩
    | rotate d count => exact ⟨.ror .q (.reg d) count, rfl⟩

theorem scheduleOpLinear (op : ScheduleOp) : linear op.instr = true := by
  cases op with
  | core r _ => cases r <;> rfl
  | load | shift | save => rfl

private theorem schedulePC (code : List ScheduleOp) (s : Cpu) (live : s.ms = none)
    (forms : code.all ScheduleOp.valid = true) :
    (run (code.map ScheduleOp.instr) s).rip =
      s.rip + BitVec.ofNat 64 ((code.map fun op => op.instr.len).sum) := by
  induction code generalizing s with
  | nil => simp [run]
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at forms
    have step := scheduleStep op s live forms.1
    change (run (tail.map ScheduleOp.instr) (X86.step op.instr s)).rip =
      s.rip + BitVec.ofNat 64 (op.instr.len + (tail.map fun od => od.instr.len).sum)
    rw [ih _ step.2 forms.2, linear_pc (scheduleOpForm op) live step.2 (scheduleOpLinear op),
      BitVec.add_assoc, BitVec.ofNat_add]

def ScheduleOp.keeps (r : GPR) : ScheduleOp → Bool
  | .core op _ => decide (op.destination ≠ r)
  | .load dst _ | .shift dst _ => decide (dst ≠ r)
  | .save _ => true

theorem evalKeeps (op : ScheduleOp) (s : DataState) (r : GPR)
    (holds : op.keeps r = true) : (op.eval s).regs.get r = s.regs.get r := by
  cases op with
  | core i w =>
    cases i <;> simp_all [ScheduleOp.keeps, ScheduleOp.eval, RoundOp.eval, RoundOp.destination, putWord,
      Regs.get_set_ne]
  | load | shift | save =>
    simp_all [ScheduleOp.keeps, ScheduleOp.eval, putWord, Regs.get_set_ne]

private theorem codeKeeps (code : List ScheduleOp) (s : DataState) (r : GPR)
    (holds : code.all (ScheduleOp.keeps r) = true) : (evalSchedule code s).regs.get r = s.regs.get r := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at holds
    exact (ih (op.eval s) holds.2).trans (evalKeeps op s r holds.1)

theorem scheduleWordControl (s : Cpu) (live : s.ms = none) :
    let out := run scheduleWordCode s
    out.rip = s.rip + 74#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rbp = s.regs.get .rbp ∧ out.regs.get .rdi = s.regs.get .rdi ∧
      out.regs.get .rsi = s.regs.get .rsi := by
  let code := lateOps ++ earlyOps ++ writeOps
  have same : code.map ScheduleOp.instr = scheduleWordCode := by decide +kernel
  have forms : code.all ScheduleOp.valid = true := by decide +kernel
  have ran := (scheduleBlock code s live forms).1
  have kept (r : GPR) (safe : code.all (ScheduleOp.keeps r) = true) :
      (run scheduleWordCode s).regs.get r = s.regs.get r := by
    change (project (run scheduleWordCode s)).regs.get r = _
    rw [← same, ran]
    exact codeKeeps _ _ _ safe
  exact ⟨(congrArg (fun cs => (run cs s).rip) same.symm).trans (schedulePC code s live forms),
    kept .rsp (by decide +kernel), kept .rbp (by decide +kernel),
    kept .rdi (by decide +kernel), kept .rsi (by decide +kernel)⟩

end Crypto.SHA512Block.X86_64
