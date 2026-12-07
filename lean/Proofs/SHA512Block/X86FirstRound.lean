import Models.SHA512BlocksImage
import Models.SHA512SeedImage
import Proofs.X86_64.WordExecution
import Proofs.SHA512Block.RoundAlgebra

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (DataState project decodeAt)
open Crypto.Reference.SHA512Block (State Word round bigSigma0 bigSigma1 choose majority)
open Crypto.SHA512Block (choose_xor majority_xor)

inductive RoundOp where
  | move (dst src : GPR)
  | binary (op : BinKind) (dst src : GPR)
  | addIndexed (dst base : GPR) (disp : Word := 0#64)
  | rotate (dst : GPR) (count : BitVec 8)

def RoundOp.instr : RoundOp → Op
  | .move dst src => .mov .q (.reg dst) (.reg src)
  | .binary op dst src => .bin op .q (.reg dst) (.reg src)
  | .addIndexed dst base disp =>
    .bin .add .q (.reg dst) (.mem {base := some base, index := some .rbp, scale := .s8, disp})
  | .rotate dst count => .rot .ror .q (.reg dst) (.imm8 count)

def putWord (s : DataState) (dst : GPR) (value : Word) : DataState :=
  {s with regs := s.regs.set dst value}

def indexedWord (s : DataState) (base : GPR) (disp : Word := 0#64) : Word :=
  s.mem.readSize .q (s.regs.get base + s.regs.get .rbp * 8 + disp)

def RoundOp.eval (i : RoundOp) (s : DataState) : DataState :=
  match i with
  | .move dst src => putWord s dst (s.regs.get src)
  | .binary op dst src =>
    let a := s.regs.get dst
    let b := s.regs.get src
    putWord s dst (match op with | .add => a + b | .xor => a ^^^ b | .and => a &&& b | _ => a)
  | .addIndexed dst base disp => putWord s dst (s.regs.get dst + indexedWord s base disp)
  | .rotate dst count => putWord s dst ((s.regs.get dst).rotateRight (count.toNat % 64))

def RoundOp.supported : RoundOp → Bool
  | .binary .add .. | .binary .xor .. | .binary .and .. => true
  | .binary .. => false
  | _ => true

set_option maxRecDepth 4096 in
theorem round_step (i : RoundOp) (s : Cpu) (len : Nat) (live : s.ms = none)
    (form : i.supported = true) :
    let out := X86.step ⟨i.instr, len⟩ s
    project out = i.eval (project s) ∧ out.ms = none := by
  cases i with
  | binary op dst src =>
    cases op <;> simp_all [RoundOp.supported, RoundOp.instr, RoundOp.eval, X86.step, Cpu.stopped,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit, project, putWord, Flags.addResult, Value.writeView]
  | move dst src | addIndexed dst src disp =>
    simp [RoundOp.instr, RoundOp.eval, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.setRip,
      Cpu.setFlags, project, putWord, Flags.addResult, Value.writeView, indexedWord, Ea.addr,
      Ea.offset, Scale.toVal]
  | rotate dst count =>
    simp [RoundOp.instr, RoundOp.eval, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, project, putWord,
      Value.writeView, Flags.rotMasked, Flags.rotReduced, Flags.rotResult, Size.bits]
    split <;> simp_all [BitVec.rotateRight_def]

def instructions (ops : List (RoundOp × Nat)) : List Instr :=
  ops.map fun (i, width) => ⟨i.instr, width⟩

def evalBlock (ops : List (RoundOp × Nat)) (s : DataState) : DataState :=
  ops.foldl (fun now (i, _) => i.eval now) s

theorem round_block (ops : List (RoundOp × Nat)) (s : Cpu) (live : s.ms = none)
    (form : ops.all (fun p => p.1.supported) = true) :
    let out := X86.run (instructions ops) s
    project out = evalBlock ops (project s) ∧ out.ms = none := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, live⟩
  | cons pair rest ih =>
    obtain ⟨i, len⟩ := pair
    simp only [List.all_cons, Bool.and_eq_true] at form
    obtain ⟨proj, ok⟩ := round_step i s len live form.1
    obtain ⟨final, running⟩ := ih (X86.step ⟨i.instr, len⟩ s) ok form.2
    exact ⟨final.trans (congrArg (evalBlock rest) proj), running⟩

def wordsCodeAt (disp : Word) : List (RoundOp × Nat) :=
  let width := if disp = 0 then 4 else 5
  [(.addIndexed .r15 .rcx disp, width), (.addIndexed .r15 .rsp disp, width)]

def wordsCode : List (RoundOp × Nat) := wordsCodeAt 0#64

def sigma1Code : List (RoundOp × Nat) := [
  (.move .rax .r12, 3),
  (.rotate .rax 0xe#8, 4),
  (.move .rbx .r12, 3),
  (.rotate .rbx 0x12#8, 4),
  (.binary .xor .rax .rbx, 3),
  (.move .rbx .r12, 3),
  (.rotate .rbx 0x29#8, 4),
  (.binary .xor .rax .rbx, 3),
  (.binary .add .r15 .rax, 3)
]

def chooseCode : List (RoundOp × Nat) := [
  (.move .rax .r13, 3),
  (.binary .xor .rax .r14, 3),
  (.binary .and .rax .r12, 3),
  (.binary .xor .rax .r14, 3),
  (.binary .add .r15 .rax, 3),
  (.binary .add .r11 .r15, 3)
]

def sigma0Code : List (RoundOp × Nat) := [
  (.move .rax .r8, 3),
  (.rotate .rax 0x1c#8, 4),
  (.move .rbx .r8, 3),
  (.rotate .rbx 0x22#8, 4),
  (.binary .xor .rax .rbx, 3),
  (.move .rbx .r8, 3),
  (.rotate .rbx 0x27#8, 4),
  (.binary .xor .rax .rbx, 3),
  (.binary .add .r15 .rax, 3)
]

def majorityCode : List (RoundOp × Nat) := [
  (.move .rax .r8, 3),
  (.binary .xor .rax .r9, 3),
  (.binary .and .rax .r10, 3),
  (.move .rbx .r8, 3),
  (.binary .and .rbx .r9, 3),
  (.binary .xor .rax .rbx, 3),
  (.binary .add .r15 .rax, 3)
]

def roundAt (disp : Word) := wordsCodeAt disp ++ sigma1Code ++ chooseCode ++ sigma0Code ++ majorityCode

def firstRound := roundAt 0#64
def firstRoundImage := (Crypto.SHA512Blocks.Image.X86_64.drop 51).take 33

set_option maxRecDepth 8192 in
theorem firstRound_decodes : firstRoundImage.mapM (fun bytes => decodeAt bytes 0) =
    some (instructions firstRound) := by
  decide +kernel

def workingState (s : DataState) : State :=
  ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11,
   s.regs.get .r12, s.regs.get .r13, s.regs.get .r14, s.regs.get .r15⟩

def rotatedState (s : State) : State := ⟨s.h, s.a, s.b, s.c, s.d, s.e, s.f, s.g⟩

private theorem eval_append (front back : List (RoundOp × Nat)) (s : DataState) :
    evalBlock (front ++ back) s = evalBlock back (evalBlock front s) := by
  simp [evalBlock, List.foldl_append]

set_option maxRecDepth 4096 in
private theorem words_state (s : DataState) (disp : Word) :
    workingState (evalBlock (wordsCodeAt disp) s) =
      {workingState s with h := (workingState s).h + indexedWord s .rcx disp + indexedWord s .rsp disp} := by
  simp (config := {decide := true}) [workingState, evalBlock, wordsCodeAt, RoundOp.eval, putWord,
    indexedWord, Regs.get_set_same, Regs.get_set_ne]

set_option maxRecDepth 4096 in
private theorem sigma1_state (s : DataState) :
    workingState (evalBlock sigma1Code s) =
      {workingState s with h := (workingState s).h + bigSigma1 (workingState s).e} := by
  simp (config := {decide := true}) [workingState, evalBlock, sigma1Code, RoundOp.eval, putWord,
    bigSigma1, Regs.get_set_same, Regs.get_set_ne]

set_option maxRecDepth 4096 in
private theorem choose_state (s : DataState) :
    let a := workingState s
    let h := a.h + choose a.e a.f a.g
    workingState (evalBlock chooseCode s) = {a with h, d := a.d + h} := by
  simp (config := {decide := true}) [workingState, evalBlock, chooseCode, RoundOp.eval, putWord,
    choose_xor, Regs.get_set_same, Regs.get_set_ne]

set_option maxRecDepth 4096 in
private theorem sigma0_state (s : DataState) :
    workingState (evalBlock sigma0Code s) =
      {workingState s with h := (workingState s).h + bigSigma0 (workingState s).a} := by
  simp (config := {decide := true}) [workingState, evalBlock, sigma0Code, RoundOp.eval, putWord,
    bigSigma0, Regs.get_set_same, Regs.get_set_ne]

set_option maxRecDepth 4096 in
private theorem majority_state (s : DataState) :
    let a := workingState s
    workingState (evalBlock majorityCode s) = {a with h := a.h + majority a.a a.b a.c} := by
  simp (config := {decide := true}) [workingState, evalBlock, majorityCode, RoundOp.eval, putWord,
    majority_xor, Regs.get_set_same, Regs.get_set_ne]

theorem roundAt_state (s : DataState) (disp : Word) :
    rotatedState (workingState (evalBlock (roundAt disp) s)) =
      round (indexedWord s .rsp disp) (indexedWord s .rcx disp) (workingState s) := by
  simp only [roundAt, eval_append, majority_state, sigma0_state, choose_state, sigma1_state,
    words_state, rotatedState, round]
  congr 1 <;> ac_rfl

theorem firstRound_state (s : Cpu) (live : s.ms = none) :
    let before := project s
    let out := X86.run (instructions firstRound) s
    rotatedState (workingState (project out)) =
      round (indexedWord before .rsp) (indexedWord before .rcx) (workingState before) ∧
      out.ms = none := by
  obtain ⟨effect, running⟩ := round_block firstRound s live (by decide +kernel)
  refine ⟨?_, running⟩
  dsimp only
  rw [effect]
  exact roundAt_state _ 0#64

end Crypto.SHA512Block.X86_64
