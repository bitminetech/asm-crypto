import Proofs.BlsG1Double.X86StandardAddSubStage
import Proofs.BlsG1Double.X86StandardLeafMul
import Proofs.BlsG1Double.X86StandardChildSaved

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.BlsG1Double.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus)
open Crypto.ChaCha20.X86_64 (execute)

def leafCode : Operation → List Instr
  | .add => Crypto.BlsFpAdd.X86_64.Standard.fullCode
  | .sub => Crypto.BlsFpSub.X86_64.Standard.fullCode
  | .mul => Crypto.BlsFpMul.X86_64.StandardCall.stagedCode

theorem child_pipeline {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) stage s) (placed : Placed base s)
    (pc : s.rip = callee base stage) (live : s.ms = none) (pool : Pool base s)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (left : operandValue (layout c.cpu) (byteView s.mem) stage.left < modulus)
    (right : operandValue (layout c.cpu) (byteView s.mem) stage.right < modulus) :
    let out := execute (leafCode stage.operation) s
    ∃ events, LinkedReplay (family base) c.authority s events out ∧
      StageEffect (layout c.cpu) stage (byteView s.mem) (byteView out.mem) ∧
      out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .rbp = s.regs.get .rbp ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.ms = none ∧ out.regs.get .rax = 0#64 := by
  rcases stage with ⟨op,i,a,b⟩
  cases op with
  | add =>
    obtain ⟨events,run,effect,active,back,stack,zero⟩ :=
      add_stage c atLeaf placed pc live (pool.modulus .add) left right ret
    have rbx := SavedAdd.saved_registers s live 0
    have rbp := SavedAdd.saved_registers s live 1
    exact ⟨events,run,effect,rbx,rbp,stack,back,active,zero⟩
  | sub =>
    obtain ⟨events,run,effect,active,back,stack,zero⟩ :=
      sub_stage c atLeaf placed pc live (pool.modulus .sub) left right ret
    have rbx := SavedSub.saved_registers s live 0
    have rbp := SavedSub.saved_registers s live 1
    exact ⟨events,run,effect,rbx,rbp,stack,back,active,zero⟩
  | mul =>
    obtain ⟨events,run,effect,active,back,stack,zero,rbp,rbx⟩ :=
      mul_stage c atLeaf placed pc live (pool.modulus .mul) pool.inverse right ret
    exact ⟨events,run,effect,rbx,rbp,stack,back,active,zero⟩

end Crypto.BlsG1Double.Standard.X86_64
