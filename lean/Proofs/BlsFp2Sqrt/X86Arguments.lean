import Proofs.BlsFp2Sqrt.X86Entry

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg move_effect)

abbrev Site := Fin 12

def site (i : Site) : CallSite := sites[i.val]'(by change i.val < 12; exact i.isLt)

def Pointer.address (s : Cpu) : Pointer → Val
  | .input k => s.regs.get .rbp + BitVec.ofNat 64 (48 * k.val)
  | .work k => s.regs.get .rsp + BitVec.ofNat 64 (48 * k.val)
  | .sqrtExponent => s.regs.get .r14

def second (i : Site) (s : Cpu) (base : Val) : Val :=
  if (site i).half then (halfArea base).base else (site i).secondArg.address s

def third (i : Site) (s : Cpu) : Val :=
  ((site i).thirdArg.map (Pointer.address s)).getD (s.regs.get .rdx)

def target (i : Site) (base : Val) : Val := base + BitVec.ofInt 64 (site i).routine.delta
def resume (i : Site) (base : Val) : Val := base + BitVec.ofNat 64 ((site i).offset + 5)

def arguments (i : Site) (s : Cpu) : Cpu := execute (site i).prepare s

structure Prepared (i : Site) (base : Val) (s out : Cpu) : Prop where
  registers : out.regs = ((s.regs.set .rdi ((site i).firstArg.address s)).set .rsi (second i s base)).set .rdx (third i s)
  pc : out.rip = base + BitVec.ofNat 64 (site i).offset
  live : out.ms = none
  memory : out.mem = s.mem

private theorem step_lea_pointer (s : Cpu) (d r : GPR) (disp : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.lea .q d {base := some r, disp := disp}, n⟩ s =
      { s with
        regs := s.regs.set d (s.regs.get r + disp)
        rip := s.rip + BitVec.ofNat 64 n } := by
  exact lea_reg s d r disp n live

private theorem step_lea_relative (s : Cpu) (d : GPR) (disp : Val) (live : s.ms = none) :
    step ⟨.lea .q d {ripRel := true, disp := disp}, 7⟩ s =
      { s with
        regs := s.regs.set d (s.rip + 7#64 + disp)
        rip := s.rip + 7#64 } := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip,
    Value.writeView_q]

private theorem step_move (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg r), 3⟩ s =
      {s with regs := s.regs.set d (s.regs.get r), rip := s.rip + 3#64} :=
  move_effect s d r live

private theorem set_current (r : GPR) (regs : Regs) : regs.set r (regs.get r) = regs := by
  cases regs
  cases r <;> rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem prepare_effect (i : Site) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (site i).start) :
    Prepared i base s (arguments i s) := by
  fin_cases i <;> constructor <;>
    simp (config := {decide := true}) [arguments, site, sites, CallSite.start, CallSite.prepare,
      Pointer.arg, Pointer.address, second, third, execute, step_lea_pointer, step_move, step_lea_relative, live,
      Regs.get_set_ne, Regs.get_set_same, pc, BitVec.add_assoc, halfArea]
  all_goals first | rfl | symm; exact set_current .rdx _

theorem call_effect (i : Site) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (site i).offset)
    (canonicalTarget : canonical (target i base) = true) :
    step (site i).call s =
      { s with
        regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume i base)
        rip := target i base } := by
  have next : s.rip + 5#64 = resume i base := by
    rw [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have dest : s.rip + 5#64 + BitVec.ofInt 64 ((site i).routine.delta - (site i).offset - 5) =
      target i base := by
    rw [pc, target, BitVec.add_assoc, BitVec.add_assoc]
    cases build with | mk adx => cases adx <;> fin_cases i <;> rfl
  rw [CallSite.call, step_call_rel _ live (dest.symm ▸ canonicalTarget), dest, next]
  rfl

end Crypto.BlsFp2Sqrt.X86_64
