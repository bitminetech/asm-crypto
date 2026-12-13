import Proofs.BlsPsi.X86ADXCoordinateGeometry
import Proofs.BlsPsi.X86ADXLocal
import Proofs.BlsPsi2.X86Arguments

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsPsi2.X86_64 (ripAddress)

def multiplierAddress : Instr :=
  ripAddress .r12 (BitVec.ofInt 64 (x86ADXMultipliersDelta-149))

def multipliersReady (s : Cpu) : Cpu := step multiplierAddress s

theorem multipliers_form (s : Cpu) (live : s.ms = none) :
    multipliersReady s = {s with
      regs := s.regs.set .r12 (s.rip+7#64+BitVec.ofInt 64 (x86ADXMultipliersDelta-149))
      rip := s.rip+7#64} := by
  simp (config := {decide := true}) [multipliersReady,multiplierAddress,ripAddress,step,Cpu.stopped,live,
    Cpu.setReg,Cpu.setRip,Ea.offset,BitVec.add_assoc]

theorem multipliers_register {base : Val} {c : Invocation base} {s : Cpu} (r : AffineReturned c s) :
    (multipliersReady s).regs.get .r12 = (multipliersArea base).base := by
  rw [multipliers_form _ r.live,Regs.get_set_same,r.pc,multipliersArea,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem multipliers_replay {base : Val} {c : Invocation base} {s : Cpu} (r : AffineReturned c s) :
    LinkedReplay (wrapper base) c.authority s (localTrace [multiplierAddress] s) (multipliersReady s) := by
  have live : (multipliersReady s).ms = none := (congrArg Cpu.ms (multipliers_form _ r.live)).trans r.live
  exact walk_local (by decide +kernel : checkPacket 142 [multiplierAddress] = true) (by decide +kernel)
    r.pc (r.code .wrapper) (c.rights .wrapper) ⟨⟨[],rfl,by simp⟩,trivial⟩ live

end Crypto.BlsPsi.X86_64.ADX
