import Models.KzgChallengeProfiles
import Proofs.HMACSHA256.X86Guard
import Proofs.HMACSHA256.X86Frame
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.Challenge.X86_64.Qualified

open X86
open Crypto.Kzg.Challenge.Profiles
open Crypto.HMACSHA256.X86_64 (branch_step decodeRange returnCode saveCode)

inductive Profile where
  | linux | linuxSha | windows | windowsSha | macos | macosSha
  deriving DecidableEq

def Profile.probe : Profile → Linked
  | .linux => linux_x86_64_probe
  | .linuxSha => linux_x86_64_sha_probe
  | .windows => windows_x86_64_probe
  | .windowsSha => windows_x86_64_sha_probe
  | .macos => macos_x86_64_probe
  | .macosSha => macos_x86_64_sha_probe

def Profile.delivery : Profile → Linked
  | .linux => linux_x86_64_runner
  | .linuxSha => linux_x86_64_sha_runner
  | .windows => windows_x86_64_runner
  | .windowsSha => windows_x86_64_sha_runner
  | .macos => macos_x86_64_probe
  | .macosSha => macos_x86_64_sha_probe

def routine (linked : Linked) : Crypto.HMACSHA256.Routine := ⟨0, linked.instructions⟩

def guardCode : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .rdx}) (.imm 131240#64), 7⟩,
   ⟨.jcc .b 137#64, 6⟩]

def rejectCode : List Instr := ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩ :: returnCode 8#64 4

def checked (linked : Linked) : Prop :=
  decodeRange (routine linked) 0 7 = some (saveCode .key) ∧
    decodeRange (routine linked) 14 2 = some guardCode ∧
    decodeRange (routine linked) 164 9 = some rejectCode

theorem probe_decoded (profile : Profile) : checked profile.probe := by
  cases profile <;> unfold checked <;> decide +kernel

theorem delivery_decoded (profile : Profile) : checked profile.delivery := by
  cases profile <;> unfold checked <;> decide +kernel

private theorem compare (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rdx}) (.imm 131240#64), 7⟩ s =
      { s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx)) 131240#64 s.flags,
        rip := s.rip + 7#64 } := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset]

theorem guard_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 150#64) = true) :
    X86.run guardCode s =
      { s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx)) 131240#64 s.flags,
        rip := s.rip + (if (s.mem.readSize .q (s.regs.get .rdx)).toNat < 131240
          then 150#64 else 13#64) } := by
  simp only [guardCode, X86.run, List.foldl_cons, List.foldl_nil]
  rw [compare _ live, branch_step]
  · simp [Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, BitVec.add_assoc]
    split <;> rfl
  · exact live
  · simpa only [BitVec.add_assoc] using target

#print axioms guard_effect

end Crypto.Kzg.Challenge.X86_64.Qualified
