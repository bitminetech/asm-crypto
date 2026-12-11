import Proofs.Ed25519FePow.X86FreshSerial

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Environment Event ReportedAccess platformState savedReg scalar_platform_frame)
open Crypto.X25519.Invert.X86_64 (shiftByCL testLowBit continueRound)
open EthLib.Base.ByteOrder (ofLE)

theorem LinkedForm.platform {i : Instr} (form : LinkedForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | ordinary form =>
    cases form with
    | localInstruction form => exact Crypto.Ed25519.FeMul.X86_64.platform_step _ _ form live
    | directCall disp eq =>
      subst i
      by_cases target : canonical (s.rip + 5#64 + disp) = true <;>
        simp [step, Cpu.stopped, live, Cpu.halt, Cpu.push, Cpu.writeMem, Cpu.setReg, Cpu.setRip, target, platformState]
    | variableShift eq =>
      subst i
      by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
        simp [shiftByCL, X86.step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand, Cpu.writeOperand,
          Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, platformState] <;> rfl
    | testByte eq =>
      subst i
      exact scalar_platform_frame _ s ⟨.bin .test .b (.reg .rax) (.imm 1#64), rfl⟩
    | roundBranch eq =>
      subst i
      exact scalar_platform_frame _ s ⟨.branch .ge (-72#64), rfl⟩
  | selectLimb eq =>
    subst i
    exact scalar_platform_frame _ s ⟨.shr .q (.reg .rax) 6#8, rfl⟩
  | branch cond disp len eq =>
    subst i
    exact scalar_platform_frame _ s ⟨.branch cond disp, rfl⟩
  | jump eq =>
    subst i
    exact scalar_platform_frame _ s ⟨.jump 40#64, rfl⟩

theorem LinkedReplay.platform {base : Val} {a : Authority} {s t : Cpu} {seen : List Event}
    (run : LinkedReplay base a s seen t) : platformState t = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (form.platform _ live)

def Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (borrowScope base c.cpu)

structure ScheduledResult {base : Val} (c : Call base) (out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  sp : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  callee : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  machine : platformState out = platformState c.cpu
  value : fieldAt out (outputArea c.cpu).base =
    foldedReference (fieldAt c.cpu (inputArea c.cpu).base) (fieldAt c.cpu (exponentArea c.cpu).base)
  residue : RepresentsPower (fieldAt c.cpu (inputArea c.cpu).base) (fieldAt c.cpu (exponentArea c.cpu).base)
    (fieldAt out (outputArea c.cpu).base)
  frame : ∀ p : Val, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

theorem schedule_path {base : Val} (c : Call base) (env : c.Environment) {seen : List Event} {serial : Cpu}
    (run : LinkedReplay base c.auth c.cpu seen serial) :
    ∃ mem, LinkedSchedule base c.auth env 0 c.cpu seen {serial with mem := mem} ∧
      KeepsBorrowed (borrowScope base c.cpu) serial.mem.read mem.read := by
  have wrapperHeld (j : Nat) (fits : j < byteLength instructions) :
      (borrowScope base c.cpu).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inl (caller_region_contains_offset _ c.wrapperValid _ fits))
  have multiplierHeld (j : Nat) (fits : j < byteLength childInstructions) :
      (borrowScope base c.cpu).protected (base + BitVec.ofNat 64 multiplierOffset + BitVec.ofNat 64 j) :=
    .inl (.inr (.inl (caller_region_contains_offset _ c.multiplierValid _ fits)))
  obtain ⟨mem, ran, preserved⟩ := run.scheduled env c.permissions wrapperHeld multiplierHeld 0 c.cpu.mem
    (KeepsBorrowed.refl _ _)
  have home : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [home] at ran
  exact ⟨mem, ran, preserved⟩

private theorem ambient_rel_result {base : Val} (c : Call base) {t : Cpu} (evidence : SerialResult c t)
    (machine : platformState t = platformState c.cpu) (mem : Mem)
    (same : KeepsBorrowed (borrowScope base c.cpu) t.mem.read mem.read) :
    ScheduledResult c {t with mem := mem} := by
  have output : fieldAt {t with mem := mem} (outputArea c.cpu).base = fieldAt t (outputArea c.cpu).base := by
    apply field_eq_of_bytes
    intro i
    exact same _ (.inr (.inr (caller_region_contains_offset _ c.outputValid _ i.isLt)))
  refine ⟨evidence.live, evidence.pc, evidence.sp, evidence.status, evidence.callee, machine,
    output.trans evidence.value, ?_, ?_⟩
  · rw [output, evidence.value]
    exact foldedReference_rfc _ _ c.exponentFits
  · intro p held readonly
    exact (same p held).trans (evidence.frame p readonly)

theorem ambient_result {base : Val} (c : Call base) (env : c.Environment) :
    ∃ out seen, LinkedSchedule base c.auth env 0 c.cpu seen out ∧
      seen.length ≤ instructionBound ∧ ScheduledResult c out ∧
      ∀ e ∈ seen, CallAccess (borrowScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have serial := run_serial c
  have same : SameCallerPublic c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨seen, count, run, _⟩ := serial_paired same
  obtain ⟨mem, ran, held⟩ := schedule_path c env run
  have result := ambient_rel_result c serial run.platform mem held
  exact ⟨_, seen, ran, count, result, run.borrowed_accesses c.permissions⟩

end Crypto.Ed25519.FePow.X86_64
