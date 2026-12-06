import Proofs.BlsFpSqrt.X86CompareSeries

namespace Crypto.BlsFpSqrt.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append leaWord lea_word_effect)
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg.ARM64 (readWords)

def reject : Instr := ⟨.jcc .ne 111#64, 2⟩

theorem reject_checked : statusBranch.mapM decodeChunk = some [reject] := by decide +kernel

theorem decoder_scan : compare.mapM decodeChunk =
    some (compareSetup ++ (repetitions 6 ++ [compareTest])) := by decide +kernel

def compareStart (s : Cpu) : Cpu := execute compareSetup s

structure Started (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = s.rip + 11#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rbx = s.regs.get .rbx
  source : t.regs.get .rbp = s.regs.get .rbp
  left : t.regs.get .rcx = s.regs.get .rsp + 48#64
  right : t.regs.get .rdx = s.regs.get .rbp
  zero : t.regs.get .rax = 0#64

private theorem zero_rax (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} } := by
  rw [step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

theorem compare_start (s : Cpu) (live : s.ms = none) : Started s (compareStart s) := by
  unfold compareStart
  simp only [compareSetup, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live),
    zero_rax _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [live, Regs.get_set_ne, BitVec.add_assoc]

private theorem tested (s : Cpu) (live : s.ms = none) :
    step compareTest s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags)).setRip
        (s.rip + 3#64) := by
  simp [compareTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg]

private theorem choice (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 113#64) = true) :
    step reject s = {s with rip := s.rip + (if s.flags.zf then 2#64 else 113#64)} := by
  cases zero : s.flags.zf <;>
    simp [reject, step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, zero, Cpu.setRipChecked,
      target, Cpu.setRip, BitVec.add_assoc]

def equalLimbs (s : Cpu) : Bool :=
  (readWords (byteView s.mem) (s.regs.get .rsp + 48#64)).value ==
    (readWords (byteView s.mem) (s.regs.get .rbp)).value

def chosen (s : Cpu) : Cpu :=
  step reject (step compareTest (execute (repetitions 6) (compareStart s)))

theorem chosen_code (s : Cpu) : execute (compareSetup ++ (repetitions 6 ++ [compareTest, reject])) s = chosen s := by
  rw [execute_append, execute_append]
  rfl

structure Decided (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + (if equalLimbs s then 118#64 else 229#64)
  memory : out.mem = s.mem
  stack : out.regs.get .rsp = s.regs.get .rsp
  destination : out.regs.get .rbx = s.regs.get .rbx

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem decide_words (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 229#64) = true) : Decided s (chosen s) := by
  let ready := compareStart s
  let mid := execute (repetitions 6) ready
  have h := compare_start s live
  have m := scan 6 ready h.live
  have pc : mid.rip = s.rip + 113#64 := by
    rw [m.pc, h.pc, BitVec.add_assoc]; rfl
  have ms : mid.ms = none := m.live.trans h.live
  let flags := (mid.undefBit.2.setFlags (Flags.logic .q (mid.regs.get .rax) mid.undefBit.1 mid.flags)).setRip
    (mid.rip + 3#64)
  have matchResult : flags.flags.zf = equalLimbs s := by
    change (Value.trunc .q (mid.regs.get .rax) == 0#64) = _
    rw [Value.trunc_q]
    rw [m.difference, h.memory, h.left, h.right, h.zero, accumulate_six]
    apply Bool.eq_iff_iff.mpr
    simp only [equalLimbs, beq_iff_eq]
    exact differences_zero _ _
  have route : flags.rip = s.rip + 116#64 := by change mid.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have alive : flags.ms = none := ms
  change Decided s (step reject (step compareTest mid))
  rw [tested _ ms]
  change Decided s (step reject flags)
  rw [choice _ alive (by rw [route, BitVec.add_assoc]; exact target)]
  constructor
  · exact ms
  · change flags.rip + (if flags.flags.zf then 2#64 else 113#64) = _
    rw [route, matchResult]
    cases equalLimbs s <;> simp [BitVec.add_assoc]
  · have keep : ∀ x : Cpu, ((x.undefBit.2.setFlags
        (Flags.logic .q (x.regs.get .rax) x.undefBit.1 x.flags)).setRip (x.rip + 3#64)).mem = x.mem :=
        fun _ => rfl
    change flags.mem = s.mem
    rw [show flags.mem = mid.mem from keep mid]
    exact m.memory.trans h.memory
  · have keep : ∀ x : Cpu, ((x.undefBit.2.setFlags
        (Flags.logic .q (x.regs.get .rax) x.undefBit.1 x.flags)).setRip (x.rip + 3#64)).regs = x.regs :=
        fun _ => rfl
    change flags.regs.get .rsp = s.regs.get .rsp
    rw [show flags.regs = mid.regs from keep mid]
    exact m.stack.trans h.stack
  · have keep : ∀ x : Cpu, ((x.undefBit.2.setFlags
        (Flags.logic .q (x.regs.get .rax) x.undefBit.1 x.flags)).setRip (x.rip + 3#64)).regs = x.regs :=
        fun _ => rfl
    change flags.regs.get .rbx = s.regs.get .rbx
    rw [show flags.regs = mid.regs from keep mid]
    exact m.destination.trans h.destination

end Crypto.BlsFpSqrt.X86_64
