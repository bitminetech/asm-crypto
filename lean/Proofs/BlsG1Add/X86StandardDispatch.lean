import Proofs.BlsG1Add.X86StandardAddSubStage
import Proofs.BlsG1Add.X86StandardLeafMul
import Proofs.BlsG1Add.X86StandardChildSaved

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.BlsG1Add.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.X86_64
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus)
open Crypto.ChaCha20.X86_64 (execute)

def leafCode : Operation → List Instr
  | .add => Crypto.BlsFpAdd.X86_64.Standard.fullCode
  | .sub => Crypto.BlsFpSub.X86_64.Standard.fullCode
  | .mul => Crypto.BlsFpMul.X86_64.StandardCall.stagedCode

structure LeafReplay {base : Val} (c : Invocation base) (op : Operation)
    (s : Cpu) (events : List Event) : Prop where
  active : s.ms = none
  native : match op with
    | .add => Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.StandardImage.x86Instructions
        (Image.add.address base) c.authority s Crypto.BlsFpAdd.X86_64.Standard.fullCode events
        (execute (leafCode .add) s)
    | .sub => Crypto.X86_64.FieldReplay.Replay Crypto.BlsFpSub.X86_64.Standard.decodeChunk
        Crypto.BlsFpSub.StandardImage.x86Instructions (Image.sub.address base) c.authority s
        Crypto.BlsFpSub.X86_64.Standard.fullCode events (execute (leafCode .sub) s)
    | .mul => Crypto.BlsFpMul.X86_64.StandardCall.Inputs s (Image.mul.address base) ∧
        events = Crypto.BlsFpMul.X86_64.StandardCall.observe Crypto.BlsFpMul.X86_64.StandardCall.stagedCode s

theorem child_pipeline {base : Val} (c : Invocation base) {stage : Stage} {s : Cpu}
    (atLeaf : AtLeaf (layout c.cpu) stage s) (placed : Placed base s)
    (pc : s.rip = callee base stage) (live : s.ms = none) (pool : Pool base s)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (left : operandValue (layout c.cpu) (byteView s.mem) stage.left < modulus)
    (right : operandValue (layout c.cpu) (byteView s.mem) stage.right < modulus) :
    let out := execute (leafCode stage.operation) s
    ∃ events, LinkedReplay (family base) c.authority s events out ∧ LeafReplay c stage.operation s events ∧
      StageEffect (layout c.cpu) stage (byteView s.mem) (byteView out.mem) ∧
      out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .rbp = s.regs.get .rbp ∧
      out.regs.get .r12 = s.regs.get .r12 ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.ms = none ∧ out.regs.get .rax = 0#64 := by
  rcases stage with ⟨op,i,a,b⟩
  cases op with
  | add =>
    obtain ⟨events,run,effect,active,back,stack,zero⟩ :=
      add_stage c atLeaf placed pc live (pool.modulus .add) left right ret
    have lv : (Crypto.BlsFpNeg.X86_64.memoryWords s (s.regs.get .rdi)).value < modulus := by
      rw [words_view,atLeaf.left]; exact left
    have rv : (Crypto.BlsFpNeg.X86_64.memoryWords s (s.regs.get .rsi)).value < modulus := by
      rw [words_view,atLeaf.right]; exact right
    obtain ⟨actual,proof⟩ := Crypto.BlsFpAdd.X86_64.Standard.entry_path pc (placed.images .add) live
      ⟨(c.codeRights .add).code,(c.codeRights .add).separate⟩ (add_grants c atLeaf)
    have rbx := SavedAdd.saved_registers s live 0
    have rbp := SavedAdd.saved_registers s live 1
    have r12 := SavedAdd.saved_registers s live 2
    exact ⟨actual,lift_add proof,⟨live,proof⟩,effect,rbx,rbp,r12,stack,back,active,zero⟩
  | sub =>
    obtain ⟨events,run,effect,active,back,stack,zero⟩ :=
      sub_stage c atLeaf placed pc live (pool.modulus .sub) left right ret
    obtain ⟨actual,proof⟩ := Crypto.BlsFpSub.X86_64.Standard.entry_path pc (placed.images .sub) live
      ⟨(c.codeRights .sub).code,(c.codeRights .sub).separate⟩ (sub_grants c atLeaf)
    have rbx := SavedSub.saved_registers s live 0
    have rbp := SavedSub.saved_registers s live 1
    have r12 := SavedSub.saved_registers s live 2
    exact ⟨actual,lift_sub proof,⟨live,proof⟩,effect,rbx,rbp,r12,stack,back,active,zero⟩
  | mul =>
    obtain ⟨events,run,effect,active,back,stack,zero,rbp,rbx⟩ :=
      mul_stage c atLeaf placed pc live (pool.modulus .mul) pool.inverse right ret
    have rightBound : (Crypto.BlsFpNeg.X86_64.memoryWords s (s.regs.get .rsi)).value < modulus := by
      rw [words_view,atLeaf.right]; exact right
    obtain ⟨actual,path,answer,native,_,_,input,observed⟩ :=
      run_mul c atLeaf placed pc live (pool.modulus .mul) pool.inverse rightBound ret
    exact ⟨actual,path,⟨live,input,observed⟩,effect,rbx,rbp,native.r12,stack,back,active,zero⟩

end Crypto.BlsG1Add.Standard.X86_64
