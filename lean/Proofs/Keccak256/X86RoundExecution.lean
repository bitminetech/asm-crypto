import Proofs.Keccak256.X86Round
import Proofs.Keccak256.WordFrame
import Proofs.Keccak256.LaneRotate
import Proofs.X86_64.Memory64

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

def readWord (frame : Val) (cpu : Cpu) : Location → UInt64
  | .stack i => UInt64.ofBitVec (cpu.mem.readSize .q (wordAddress frame i))
  | .register i => UInt64.ofBitVec (cpu.regs.get (GPR.ofIndex (Fin.ofNat 16 i)))

def validLocation : Location → Prop
  | .stack i => i < 50
  | .register i => i < 16

theorem readWord_put (frame : Val) (cpu : Cpu) (dst : GPR) (value : Val)
    {loc : Location} (valid : validLocation loc) :
    readWord frame { cpu with regs := cpu.regs.set dst value } loc =
      replace (readWord frame cpu) (.register dst.index.val) (UInt64.ofBitVec value) loc := by
  cases loc with
  | stack i => rfl
  | register i =>
    have bound : i < 16 := valid
    have index : Fin.ofNat 16 i = ⟨i, bound⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt bound
    have same : GPR.ofIndex (Fin.ofNat 16 i) = dst ↔ i = dst.index.val := by
      constructor
      · intro eq
        have column := congrArg GPR.index eq
        rw [GPR.index_ofIndex, index] at column
        exact congrArg Fin.val column
      · intro eq
        rw [index, show (⟨i, bound⟩ : Fin 16) = dst.index from Fin.ext eq, GPR.ofIndex_index]
    by_cases here : i = dst.index.val
    · change UInt64.ofBitVec ((cpu.regs.set dst value).get (GPR.ofIndex (Fin.ofNat 16 i))) = _
      rw [same.mpr here, Regs.get_set_same]
      simp [replace, here]
    · have different : dst ≠ GPR.ofIndex (Fin.ofNat 16 i) := fun eq => here (same.mp eq.symm)
      simp only [readWord, replace, Location.register.injEq, here, if_false, Regs.get_set_ne _ _ _ _ different]

theorem readWord_store (frame : Val) (cpu : Cpu) (value : Val) {word : Nat}
    (bound : word < 50) {loc : Location} (valid : validLocation loc) :
    readWord frame { cpu with mem := cpu.mem.writeSize .q (wordAddress frame word) value } loc =
      replace (readWord frame cpu) (.stack word) (UInt64.ofBitVec value) loc := by
  cases loc with
  | register i => rfl
  | stack i =>
    simp only [readWord, byteView_read64, byteView_write64,
      readWord_write_word _ _ _ valid bound, replace, Location.stack.injEq]
    split <;> rfl

@[simp] theorem readWord_rip (frame : Val) (cpu : Cpu) (pc : Val) :
    readWord frame (cpu.setRip pc) = readWord frame cpu := by
  funext loc
  cases loc <;> rfl

@[simp] theorem readWord_flags (frame : Val) (cpu : Cpu) (flags : Flags) :
    readWord frame (cpu.setFlags flags) = readWord frame cpu := by
  funext loc
  cases loc <;> rfl

@[simp] theorem readWord_oracle (frame : Val) (cpu : Cpu) :
    readWord frame (cpu.undefBit.2) = readWord frame cpu := by
  funext loc
  cases loc <;> rfl

theorem memory_location {ea : Ea} {loc : Location} (h : location (.mem ea) = some loc)
    (cpu : Cpu) (nr : Val) :
    ∃ word < 50, loc = .stack word ∧ ea.addr cpu nr = wordAddress (cpu.regs.get .rsp) word := by
  unfold location at h
  by_cases valid : ea.base = some .rsp ∧ ea.index = none ∧ ea.ripRel = false ∧ ea.seg = none ∧
      ea.disp.toNat % 8 = 0 ∧ ea.disp.toNat < 400
  · rcases valid with ⟨base, index, noRip, segment, aligned, fit⟩
    have shape : loc = .stack (ea.disp.toNat / 8) := by
      simpa [guard, base, index, noRip, segment, aligned, fit] using h.symm
    have atOffset : BitVec.ofNat 64 (8 * (ea.disp.toNat / 8)) = ea.disp := by
      rw [show 8 * (ea.disp.toNat / 8) = ea.disp.toNat by omega]
      simp
    refine ⟨ea.disp.toNat / 8, by omega, shape, ?_⟩
    simp [Ea.addr, Ea.offset, base, index, noRip, segment, wordAddress, atOffset]
  · simp [guard, valid] at h

theorem readWord_operand {operand : Operand} {loc : Location} (h : location operand = some loc)
    (cpu : Cpu) (nr : Val) :
    readWord (cpu.regs.get .rsp) cpu loc = UInt64.ofBitVec (cpu.readOperand .q nr operand) := by
  cases operand with
  | reg r high =>
    cases high <;> try (simp [location] at h)
    have shape : loc = .register r.index.val := by simpa [location] using h.symm
    rw [shape]
    have index : Fin.ofNat 16 r.index.val = r.index := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt r.index.isLt
    simp [readWord, Cpu.readOperand, Cpu.getReg, index, GPR.ofIndex_index]
  | mem ea =>
    obtain ⟨word, _, rfl, address⟩ := memory_location h cpu nr
    simp [readWord, Cpu.readOperand, Cpu.readMem, address]
  | imm v => simp [location] at h

theorem readWord_writeOperand {operand : Operand} {dst : Location} (h : location operand = some dst)
    (cpu : Cpu) (nr value : Val) {loc : Location} (valid : validLocation loc) :
    readWord (cpu.regs.get .rsp) (cpu.writeOperand .q nr operand value) loc =
      replace (readWord (cpu.regs.get .rsp) cpu) dst (UInt64.ofBitVec value) loc := by
  cases operand with
  | reg r high =>
    cases high <;> try (simp [location] at h)
    have shape : dst = .register r.index.val := by simpa [location] using h.symm
    rw [shape]
    exact readWord_put _ _ _ _ valid
  | mem ea =>
    obtain ⟨word, fit, rfl, address⟩ := memory_location h cpu nr
    simp [Cpu.writeOperand, Cpu.writeMem, address, readWord_store _ _ _ fit valid]
  | imm v => simp [location] at h

@[simp] private theorem trunc_word (v : Val) : Value.trunc .q v = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes

def OutsideFrameWords (frame p : Val) : Prop :=
  ∀ word < 50, ∀ i : Fin 8, p ≠ wordAddress frame word + BitVec.ofNat 64 i.val

structure StepFrame (cpu out : Cpu) (next : Val) : Prop where
  rip : out.rip = next
  running : out.stopped = cpu.stopped
  direction : out.flags.df = cpu.flags.df
  outside : ∀ p, OutsideFrameWords (cpu.regs.get .rsp) p → out.mem.read p = cpu.mem.read p

private theorem writeFrame (cpu : Cpu) (next value : Val) {dst : Operand} {whereTo : Location}
    (destination : location dst = some whereTo) :
    StepFrame cpu ((cpu.writeOperand .q next dst value).setRip next) next := by
  cases dst with
  | reg r high => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | imm literal => simp [location] at destination
  | mem ea =>
    obtain ⟨word, bound, _, address⟩ := memory_location destination cpu next
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro p outside
    change (cpu.mem.writeSize .q (ea.addr cpu next) value).read p = cpu.mem.read p
    rw [← Crypto.X86_64.byteView_read, ← Crypto.X86_64.byteView_read, address, byteView_write64]
    have preserved : ((byteView cpu.mem).write64 (wordAddress (cpu.regs.get .rsp) word) value).cells p =
        (byteView cpu.mem).cells p := by
      apply Crypto.ARM64.Imported.write64_cells_outside
      by_contra! hit
      let k : Fin 8 := ⟨(p - wordAddress (cpu.regs.get .rsp) word).toNat, hit⟩
      exact outside word bound k (Crypto.ARM64.Imported.address_reconstruct _ _).symm
    unfold Arm64.Memory.read8
    rw [preserved]

theorem move_word (cpu : Cpu) (size : Nat) (rc : UInt64) {dst src : Operand}
    (running : cpu.stopped = false) (unlocked : (Op.mov .q dst src).lockIllegal = false)
    (operands : wellFormed2 dst src = true) {whereTo : Location}
    (destination : location dst = some whereTo) (valueTerm : Term)
    (value : UInt64.ofBitVec (cpu.readOperand .q (cpu.rip + BitVec.ofNat 64 size) src) =
      valueTerm.eval (readWord (cpu.regs.get .rsp) cpu) rc)
    {loc : Location} (valid : validLocation loc) :
    let out := X86.step ⟨.mov .q dst src, size⟩ cpu
    StepFrame cpu out (cpu.rip + BitVec.ofNat 64 size) ∧
      readWord (cpu.regs.get .rsp) out loc =
        runWords rc [⟨whereTo, valueTerm⟩] (readWord (cpu.regs.get .rsp) cpu) loc := by
  have execution : X86.step ⟨.mov .q dst src, size⟩ cpu =
      (cpu.writeOperand .q (cpu.rip + BitVec.ofNat 64 size) dst
        (cpu.readOperand .q (cpu.rip + BitVec.ofNat 64 size) src)).setRip
        (cpu.rip + BitVec.ofNat 64 size) := by
    simp only [X86.step, running, unlocked, operands, Bool.false_eq_true, if_false, Bool.not_true]
  dsimp only
  rw [execution]
  refine ⟨writeFrame cpu _ _ destination, ?_⟩
  rw [readWord_rip, readWord_writeOperand destination cpu _ _ valid, value]
  rfl

theorem complement_word (cpu : Cpu) (size : Nat) (rc : UInt64) {dst : Operand}
    (running : cpu.stopped = false) (unlocked : (Op.un .not .q dst).lockIllegal = false)
    {place : Location} (destination : location dst = some place)
    {loc : Location} (valid : validLocation loc) :
    let out := X86.step ⟨.un .not .q dst, size⟩ cpu
    StepFrame cpu out (cpu.rip + BitVec.ofNat 64 size) ∧
      readWord (cpu.regs.get .rsp) out loc =
        runWords rc [⟨place, .not (.read place)⟩] (readWord (cpu.regs.get .rsp) cpu) loc := by
  let next := cpu.rip + BitVec.ofNat 64 size
  have execution : X86.step ⟨.un .not .q dst, size⟩ cpu =
      (cpu.writeOperand .q next dst (~~~cpu.readOperand .q next dst)).setRip next := by
    simp only [X86.step, running, unlocked, Bool.false_eq_true, if_false, trunc_word, next]
  dsimp only
  rw [execution]
  refine ⟨writeFrame cpu _ _ destination, ?_⟩
  rw [readWord_rip, readWord_writeOperand destination cpu _ _ valid]
  simp [runWords, Term.eval, readWord_operand destination cpu next]

theorem rotate_word (cpu : Cpu) (size : Nat) (rc : UInt64) (count : BitVec 8) {dst : Operand}
    (running : cpu.stopped = false)
    (unlocked : (Op.rot .rol .q dst (.imm8 count)).lockIllegal = false)
    {place : Location} (destination : location dst = some place)
    {loc : Location} (valid : validLocation loc) :
    let out := X86.step ⟨.rot .rol .q dst (.imm8 count), size⟩ cpu
    StepFrame cpu out (cpu.rip + BitVec.ofNat 64 size) ∧
      readWord (cpu.regs.get .rsp) out loc =
        runWords rc [⟨place, .rotate (.read place) (count.toNat % 64)⟩]
          (readWord (cpu.regs.get .rsp) cpu) loc := by
  let next := cpu.rip + BitVec.ofNat 64 size
  let n := count.toNat % 64
  let initial := cpu.readOperand .q next dst
  let result := initial.rotateLeft n
  let extra := cpu.undefBit.2.setFlags (Flags.rotFlags .rol .q initial result n n cpu.undefBit.1 cpu.flags)
  have rotation : Flags.rotResult .rol .q initial cpu.flags.cf n = result := by
    have bound : n < 64 := Nat.mod_lt _ (by decide)
    simp [result, Flags.rotResult, Size.bits, BitVec.rotateLeft_def, Nat.mod_eq_of_lt bound]
  have execution : X86.step ⟨.rot .rol .q dst (.imm8 count), size⟩ cpu =
      (if n = 0 then (cpu.writeOperand .q next dst result).setRip next
       else (extra.writeOperand .q next dst result).setRip next) := by
    simp only [X86.step, running, unlocked, Bool.false_eq_true, if_false]
    simp [next, n, Flags.rotMasked, Flags.rotReduced, Size.bits, extra,
      ← rotation, initial]
  have shifted : UInt64.ofBitVec result =
      EthLib.Cryptography.Hash.Keccak.rotl (readWord (cpu.regs.get .rsp) cpu place) n.toUInt64 := by
    rw [readWord_operand destination cpu next]
    exact rotateLeft_lane _ _ (Nat.mod_lt _ (by decide))
  dsimp only
  rw [execution]
  split
  · refine ⟨writeFrame cpu _ _ destination, ?_⟩
    rw [readWord_rip, readWord_writeOperand destination cpu _ _ valid, shifted]
    rfl
  · have frame := writeFrame extra next result destination
    refine ⟨⟨frame.rip, frame.running, frame.direction.trans rfl, frame.outside⟩, ?_⟩
    have base : extra.regs.get .rsp = cpu.regs.get .rsp := rfl
    rw [readWord_rip, ← base, readWord_writeOperand destination extra _ _ valid, base, shifted]
    simp [extra, runWords, Term.eval, n]

theorem logic_word (cpu : Cpu) (size : Nat) (rc : UInt64) (exclusive : Bool) {dst src : Operand}
    (running : cpu.stopped = false)
    (unlocked : (Op.bin (if exclusive then .xor else .and) .q dst src).lockIllegal = false)
    (operands : wellFormed2 dst src = true) {left right : Location}
    (destination : location dst = some left) (source : location src = some right)
    {loc : Location} (valid : validLocation loc) :
    let out := X86.step ⟨.bin (if exclusive then .xor else .and) .q dst src, size⟩ cpu
    StepFrame cpu out (cpu.rip + BitVec.ofNat 64 size) ∧
      readWord (cpu.regs.get .rsp) out loc =
        runWords rc [⟨left, if exclusive then .xor (.read left) (.read right) else .and (.read left) (.read right)⟩]
          (readWord (cpu.regs.get .rsp) cpu) loc := by
  let next := cpu.rip + BitVec.ofNat 64 size
  let a := cpu.readOperand .q next dst
  let b := cpu.readOperand .q next src
  let value := if exclusive then a ^^^ b else a &&& b
  let current := cpu.undefBit.2.setFlags (Flags.logic .q value cpu.undefBit.1 cpu.flags)
  have executed : X86.step ⟨.bin (if exclusive then .xor else .and) .q dst src, size⟩ cpu =
      (current.writeOperand .q next dst value).setRip next := by
    cases exclusive <;> simp only [Bool.false_eq_true, if_false, if_pos rfl] at unlocked ⊢
    all_goals simp only [X86.step, running, unlocked, operands, Bool.false_eq_true, if_false,
      Bool.not_true, trunc_word, current, value, a, b, next]
    all_goals rfl
  have frame : current.regs.get .rsp = cpu.regs.get .rsp := rfl
  dsimp only
  rw [executed]
  have effects := writeFrame current next value destination
  refine ⟨⟨effects.rip, effects.running, effects.direction.trans rfl, effects.outside⟩, ?_⟩
  rw [readWord_rip, ← frame, readWord_writeOperand destination current _ _ valid, frame]
  cases exclusive <;>
    simp [current, value, runWords, Term.eval, readWord_operand destination cpu next,
      readWord_operand source cpu next]
  all_goals rfl

private theorem checked_guard {condition : Bool} {done : Unit}
    (checked : (guard condition : Option Unit) = some done) : condition = true := by
  cases condition with
  | false => cases checked
  | true => rfl

private theorem bool_false_of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> cases h <;> rfl

private theorem constant_operand (cpu : Cpu) (nr : Val) (rc : UInt64) (ea : Ea)
    (base : ea.base = some .rsi) (index : ea.index = none) (disp : ea.disp = 0)
    (rip : ea.ripRel = false) (segment : ea.seg = none)
    (table : cpu.mem.readSize .q (cpu.regs.get .rsi) = rc.toBitVec) :
    UInt64.ofBitVec (cpu.readOperand .q nr (.mem ea)) = rc := by
  simp [Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, base, index, disp, rip, segment, table]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem roundInstruction_exec (cpu : Cpu) (rc : UInt64) (running : cpu.stopped = false)
    (table : cpu.mem.readSize .q (cpu.regs.get .rsi) = rc.toBitVec)
    {instr : Instr} {command : Assignment} (translated : roundInstruction instr = some command)
    {loc : Location} (valid : validLocation loc) :
    StepFrame cpu (X86.step instr cpu) (cpu.rip + BitVec.ofNat 64 instr.len) ∧
      readWord (cpu.regs.get .rsp) (X86.step instr cpu) loc =
        runWords rc [command] (readWord (cpu.regs.get .rsp) cpu) loc := by
  rcases instr with ⟨op, size⟩
  unfold roundInstruction at translated
  obtain ⟨_, access, translated⟩ := Option.bind_eq_some_iff.mp translated
  have unlocked : op.lockIllegal = false := bool_false_of_not_true (checked_guard access)
  cases op with
  | mov width dst src =>
    cases width <;> try (simp at translated)
    have generic (src : Operand) (wf : wellFormed2 dst src = true) {d p : Location}
        (destination : location dst = some d) (source : location src = some p)
        (unlocked : (Op.mov .q dst src).lockIllegal = false) :
        let out := X86.step ⟨.mov .q dst src, size⟩ cpu
        StepFrame cpu out (cpu.rip + BitVec.ofNat 64 size) ∧
          readWord (cpu.regs.get .rsp) out loc =
            runWords rc [⟨d, .read p⟩] (readWord (cpu.regs.get .rsp) cpu) loc :=
      move_word cpu size rc running unlocked wf destination (.read p) (readWord_operand source cpu _).symm valid
    cases src with
    | mem ea =>
      obtain ⟨_, wf, temp⟩ := Option.bind_eq_some_iff.mp translated
      by_cases fromTable : ea.base = some .rsi ∧ ea.index = none ∧ ea.disp = 0#64 ∧
          ea.ripRel = false ∧ ea.seg = none
      · rw [if_pos fromTable] at temp
        obtain ⟨dest, accepted, done⟩ := Option.bind_eq_some_iff.mp temp
        cases Option.some.inj done
        rcases fromTable with ⟨base, index, disp, rip, segment⟩
        exact move_word cpu size rc running unlocked (checked_guard wf) accepted .roundConstant
          (constant_operand cpu _ rc ea base index disp rip segment table) valid
      · rw [if_neg fromTable] at temp
        obtain ⟨dest, accepted, tail⟩ := Option.bind_eq_some_iff.mp temp
        obtain ⟨src, source, done⟩ := Option.bind_eq_some_iff.mp tail
        cases Option.some.inj done
        exact generic _ (checked_guard wf) accepted source unlocked
    | reg r high =>
      obtain ⟨_, wf, temp⟩ := Option.bind_eq_some_iff.mp translated
      obtain ⟨dest, accepted, tail⟩ := Option.bind_eq_some_iff.mp temp
      obtain ⟨src, source, done⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj done
      exact generic _ (checked_guard wf) accepted source unlocked
    | imm value =>
      obtain ⟨_, _, temp⟩ := Option.bind_eq_some_iff.mp translated
      obtain ⟨dest, accepted, tail⟩ := Option.bind_eq_some_iff.mp temp
      obtain ⟨src, source, _⟩ := Option.bind_eq_some_iff.mp tail
      simp [location] at source
  | bin k width dst src =>
    cases width <;> try (simp at translated)
    obtain ⟨_, wf, temp⟩ := Option.bind_eq_some_iff.mp translated
    obtain ⟨d, destination, tail⟩ := Option.bind_eq_some_iff.mp temp
    obtain ⟨s, source, last⟩ := Option.bind_eq_some_iff.mp tail
    cases k <;> try (simp at last)
    all_goals
      subst command
      first
      | exact logic_word cpu size rc true running unlocked (checked_guard wf) destination source valid
      | exact logic_word cpu size rc false running unlocked (checked_guard wf) destination source valid
  | un k width dst =>
    cases width <;> try (simp at translated)
    cases k <;> try (simp at translated)
    obtain ⟨d, destination, done⟩ := Option.bind_eq_some_iff.mp translated
    cases Option.some.inj done
    exact complement_word cpu size rc running unlocked destination valid
  | rot k width dst shift =>
    cases width <;> try (simp at translated)
    cases k <;> try (simp at translated)
    cases shift <;> try (simp at translated)
    obtain ⟨d, destination, done⟩ := Option.bind_eq_some_iff.mp translated
    cases Option.some.inj done
    exact rotate_word cpu size rc _ running unlocked destination valid
  | _ => simp at translated

end Crypto.Keccak256.X86_64
