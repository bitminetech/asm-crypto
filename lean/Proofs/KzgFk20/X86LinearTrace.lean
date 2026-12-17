import Proofs.KzgFk20.X86Prepare
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect store_immediate_effect storeImmediate execute_append)
open Crypto.Kzg.Challenge.X86_64 (lea_q)


open Crypto.Kzg.Challenge.X86_64 (store_reg_q)
open Crypto.Kzg.BlobToKzgCommitment.X86_64 (arguments shifted multiply)
open Crypto.Poly1305.X86_64 (step_add_operand)

open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
abbrev capacityOps := BlobToKzgCommitment.X86_64.headers

theorem reserve_and_move : allocate = partA ++ partB := by decide +kernel

theorem partA_grants {a : Authority} : Grants a partA s := by
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem partA_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace partA s = parentTrace partA t ∧ (parentTrace partA s).length = 7 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [partA,linearArgsOps,move,pc,
    parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_reg,step_lea,step_add_reg_reg,update11,update6,update0,count_effect,product_rdi_rdi_144]

theorem partB_grants {a : Authority} : Grants a partB s := by
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem partB_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace partB s = parentTrace partB t ∧ (parentTrace partB s).length = 5 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [partB,linearArgsOps,move,pc,
    parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_reg,step_lea,step_add_reg_reg,update11,update6,update0,count_effect,product_rdi_rdi_144]

theorem arguments_grants {a : Authority} : Grants a arguments s := by
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem arguments_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace arguments s = parentTrace arguments t ∧ (parentTrace arguments s).length = 6 := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide) [arguments,linearArgsOps,move,pc,
    parentTrace,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,
    step_mov_reg_reg,step_lea,step_add_reg_reg,update11,update6,update0,count_effect,product_rdi_rdi_144]

def headerEvents (s : Cpu) : List Event :=
  [(s.rip,⟨.mov .q (.mem {base := some .r8}) (.reg .rcx),3⟩,[⟨true,s.regs.get .r8,8⟩]),
   (s.rip + 3#64,multiply,[]),
   (s.rip + 7#64,⟨.bin .add .q (.reg .rcx) (.imm 37160),7⟩,[]),
   (s.rip + 14#64,⟨.mov .q (.mem {base := some .r8,disp := 8}) (.reg .rcx),4⟩,[⟨true,s.regs.get .r8 + 8#64,8⟩])]

theorem capacity_access (s : Cpu) (d : Val) (n : Nat) :
    accessList s ⟨.mov .q (.mem {base := some .r8,disp := d}) (.reg .rcx),n⟩ =
      some [⟨true,s.regs.get .r8+d,8⟩] := by
  change Crypto.Poly1305.X86_64.localAccesses s
    ⟨.mov .q (.mem {base := some .r8,disp := d}) (.reg .rcx),n⟩ = _
  simp [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes]

theorem capacity_trace (s : Cpu) (live : s.ms = none) :
    parentTrace capacityOps s = headerEvents s := by
  let u : Cpu := {s with mem := s.mem.writeSize .q (s.regs.get .r8) (s.regs.get .rcx), rip := s.rip + 3#64}
  have first : step ⟨.mov .q (.mem {base := some .r8}) (.reg .rcx),3⟩ s = u := by
    rw [store_reg_q s .r8 .rcx 0 3 live,show s.regs.get .r8 + 0 = s.regs.get .r8 from BitVec.add_zero _]
  let v := step ⟨.bin .add .q (.reg .rcx) (.imm 37160),7⟩ (step multiply u)
  obtain ⟨regs,pc,mem,ok⟩ := shifted u live
  have mid : v.regs = s.regs.set .rcx ((s.regs.get .rcx <<< 5)+37160#64) ∧ v.mem = u.mem ∧
      v.rip = s.rip + 14#64 ∧ v.ms = none := by
    unfold v
    rw [step_add_operand _ _ _ _ ok rfl]
    simp only [Cpu.readOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,regs,pc,mem,ok,BitVec.add_assoc]
    simp (config := {decide := true}) [u,Regs.set_set_same,Regs.get_set_ne,
      Poly1305.addWord_add,Value.trunc_q,Value.writeView,live,BitVec.add_assoc]
    all_goals rfl

  simp only [capacityOps,BlobToKzgCommitment.X86_64.headers,parentTrace,headerEvents,first]
  have final := observation (capacity_access v 8 4)
  have init := observation (capacity_access s 0 3)
  have sh : Crypto.P256.PointMul.X86_64.observes u multiply = some [] := rfl
  have add : Crypto.P256.PointMul.X86_64.observes (step multiply u) ⟨.bin .add .q (.reg .rcx) (.imm 37160),7⟩ = some [] := rfl
  unfold v at final mid
  simp only [← show multiply = (⟨.shift .shl .q (.reg .rcx) (.imm8 5),4⟩ : Instr) from rfl,sh,add,Option.getD_some,final,init,mid.2.2.1,mid.1,pc]
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,u,BitVec.add_assoc]

theorem capacity_grants {a : Authority} (live : s.ms = none)
    (x : MayWrite a (s.regs.get .r8)) (y : MayWrite a (s.regs.get .r8 + 8#64)) :
    Grants a capacityOps s := by
  let u : Cpu := {s with mem := s.mem.writeSize .q (s.regs.get .r8) (s.regs.get .rcx), rip := s.rip + 3#64}
  have first : step ⟨.mov .q (.mem {base := some .r8}) (.reg .rcx),3⟩ s = u := by
    rw [store_reg_q s .r8 .rcx 0 3 live,show s.regs.get .r8 + 0 = s.regs.get .r8 from BitVec.add_zero _]
  let v := step ⟨.bin .add .q (.reg .rcx) (.imm 37160),7⟩ (step multiply u)
  obtain ⟨regs,pc,mem,ok⟩ := shifted u live
  have mid : v.regs = s.regs.set .rcx ((s.regs.get .rcx <<< 5)+37160#64) ∧ v.mem = u.mem ∧
      v.rip = s.rip + 14#64 ∧ v.ms = none := by
    unfold v
    rw [step_add_operand _ _ _ _ ok rfl]
    simp only [Cpu.readOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,regs,pc,mem,ok,BitVec.add_assoc]
    simp (config := {decide := true}) [u,Regs.set_set_same,Regs.get_set_ne,
      Poly1305.addWord_add,Value.trunc_q,Value.writeView,live,BitVec.add_assoc]
    all_goals rfl

  refine ⟨⟨_,capacity_access _ 0 3,?_⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨_,capacity_access _ 8 4,?_⟩,trivial⟩
  · intro z hz;obtain rfl := List.mem_singleton.mp hz
    simpa [MayWrite] using x
  · intro z hz;obtain rfl := List.mem_singleton.mp hz
    rw [first]
    change MayWrite a (v.regs.get .r8 + 8#64)
    simpa (config := {decide := true}) [mid.1,Regs.get_set_ne] using y

end Crypto.Kzg.Fk20.X86_64
