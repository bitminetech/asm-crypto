import Proofs.KzgCellChallenge.Capacity
import Proofs.KzgCellChallenge.X86Prefix

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.CellChallenge.X86_64.Qualified

open Crypto.Kzg.CellChallenge.Profiles

inductive Profile where
  | linux | linuxSha | windows | windowsSha | macos | macosSha
  | linuxProbe | linuxShaProbe | windowsProbe | windowsShaProbe
  deriving DecidableEq

def Profile.probe : Profile → Linked
  | .linux => linux_x86_64_probe
  | .linuxSha => linux_x86_64_sha_probe
  | .windows => windows_x86_64_probe
  | .windowsSha => windows_x86_64_sha_probe
  | .macos => macos_x86_64_probe
  | .macosSha => macos_x86_64_sha_probe
  | .linuxProbe => linux_x86_64_probe
  | .linuxShaProbe => linux_x86_64_sha_probe
  | .windowsProbe => windows_x86_64_probe
  | .windowsShaProbe => windows_x86_64_sha_probe

def Profile.delivery : Profile → Linked
  | .linux => linux_x86_64_runner
  | .linuxSha => linux_x86_64_sha_runner
  | .windows => windows_x86_64_runner
  | .windowsSha => windows_x86_64_sha_runner
  | .macos => macos_x86_64_probe
  | .macosSha => macos_x86_64_sha_probe
  | .linuxProbe => linux_x86_64_probe
  | .linuxShaProbe => linux_x86_64_sha_probe
  | .windowsProbe => windows_x86_64_probe
  | .windowsShaProbe => windows_x86_64_sha_probe

open X86

def checkOps : List Instr := [
  loadQ .rax .rdi 0 3,
  ⟨.imulr .q .rax (.reg .rax) (some 48#64), 4⟩,
  loadQ .rcx .rdi 16 4,
  ⟨.imulr .q .rcx (.reg .rcx) (some 2112#64), 7⟩,
  ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩,
  ⟨.bin .add .q (.reg .rax) (.imm 112#64), 4⟩,
  loadQ .rcx .rsi 0 3,
  ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩,
  ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
  ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩,
  ⟨.lea .q .rdx {base := some .rsi, disp := 8#64}, 4⟩,
  ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩,
  ⟨.jcc .ae 18#64, 2⟩]

def shortOps : List Instr := [⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩, ⟨.ret, 1⟩]

def guardDecode (l : Linked) :=
  [0, 3, 7, 11, 18, 21, 25, 28, 31, 34, 37, 41, 44, 46, 51].mapM (decodeBytes l.instructions)

theorem guard_exact (p : Profile) : guardDecode p.delivery = some (checkOps ++ shortOps) := by
  cases p <;> decide +kernel

open Crypto.Kzg.FrMul.X86_64 (imul_low)

def required (s : Cpu) := scratchWord (s.mem.readSize .q (s.regs.get .rdi))
  (s.mem.readSize .q (s.regs.get .rdi + 16#64))

set_option maxHeartbeats 9000000 in
theorem computed (s : Cpu) (live : s.ms = none) :
    let t := run (checkOps.take 7) s
    t.regs.get .rax = required s ∧ t.regs.get .rcx = s.mem.readSize .q (s.regs.get .rsi) ∧
    t.rip = s.rip + 28#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
      (∀ r, r ≠ GPR.rax → r ≠ GPR.rcx → t.regs.get r = s.regs.get r) ∧ t.flags.df = s.flags.df := by
  simp only [checkOps, List.take_succ_cons, List.take_zero, run, List.foldl_cons, List.foldl_nil]
  rw [load_effect _ _ _ _ _ live, step_imulr .q .rax (.reg .rax) (some 48#64) (by exact live) (by decide) rfl]
  dsimp only
  rw [load_effect _ .rcx .rdi 16 4 (by exact live),
      step_imulr .q .rcx (.reg .rcx) (some 2112#64) (by exact live) (by decide) rfl]
  dsimp only
  rw [Crypto.Poly1305.X86_64.step_add_operand _ .rax (.reg .rcx) 3 (by exact live) rfl]
  dsimp only
  rw [Crypto.Poly1305.X86_64.step_add_operand _ .rax (.imm 112#64) 4 (by exact live) rfl]
  dsimp only
  rw [load_effect _ .rcx .rsi 0 3 (by exact live)]
  simp (config := {decide := true}) [Cpu.setFlags, Cpu.setReg, Cpu.setRip, Crypto.Poly1305.addWord_add, Cpu.readOperand, Cpu.getReg, Value.trunc_q, Value.writeView_q,
    Ea.addr, Ea.offset, Scale.toVal, Regs.get_set_same, Regs.get_set_ne, imul_low,
    BitVec.add_assoc, live, required, scratchWord, Flags.add, Flags.fromResult, Flags.mulFlags]
  intro r a b
  simp [Regs.get_set_ne, a, b, Ne.symm a, Ne.symm b]

open Crypto.Kzg.Challenge.X86_64 (move_q lea_q)

structure Ready (s t : Cpu) : Prop where
  pc : t.rip = (if (required s).toNat ≤ (s.mem.readSize .q (s.regs.get .rsi)).toNat
               then s.rip + 64#64 else s.rip + 46#64)
  result : t.regs.get .rdi = s.regs.get .rdx
  request : t.regs.get .rsi = s.regs.get .rdi
  work : t.regs.get .rdx = s.regs.get .rsi + 8#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  direction : t.flags.df = s.flags.df

theorem compare (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩ s =
      { s with
        flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .rax) s.flags,
        rip := s.rip + 3#64 } := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
        Cpu.setFlags, Cpu.setRip, Value.trunc_q]

set_option maxHeartbeats 6500000 in
theorem guard_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 64#64) = true) :
    Ready s (run checkOps s) := by
  let t := run (checkOps.take 7) s
  have part : run checkOps s = run (checkOps.drop 7) t := rfl
  obtain ⟨amount, avail, pc, mem, ok, saved, df⟩ := computed s live
  change t.regs.get .rax = _ at amount
  change t.regs.get .rcx = _ at avail
  change t.rip = _ at pc
  change t.mem = _ at mem
  change t.ms = _ at ok
  change ∀ r, r ≠ GPR.rax → r ≠ GPR.rcx → t.regs.get r = s.regs.get r at saved
  change t.flags.df = _ at df
  rw [part]
  change Ready s (run [⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩,
    ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩,
    ⟨.lea .q .rdx {base := some .rsi, disp := 8#64}, 4⟩,
    ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩, ⟨.jcc .ae 18#64, 2⟩] t)
  simp only [run, List.foldl_cons, List.foldl_nil]
  rw [compare t ok, move_q _ .rax .rdi _ (by exact ok), move_q _ .rdi .rdx _ (by exact ok),
    lea_q _ _ _ _ _ (by exact ok), move_q _ _ _ _ (by exact ok)]
  constructor <;> simp (config := {decide := true}) [step, Cpu.stopped, ok, Cpu.setRipChecked,
    Cpu.setRip, Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, amount, avail, pc, mem, saved, df, target]
  all_goals split <;> simp_all <;> omega

end Crypto.Kzg.CellChallenge.X86_64.Qualified
