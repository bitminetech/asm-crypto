import Proofs.KzgFk20.X86Products
import Proofs.KzgFk20.Headers
import Proofs.KzgBlobToKzgCommitment.X86Arguments

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect store_immediate_effect storeImmediate execute_append)
open Crypto.Kzg.Challenge.X86_64 (lea_q)


open Crypto.Kzg.Challenge.X86_64 (store_reg_q)
open Crypto.Kzg.BlobToKzgCommitment.X86_64 (arguments headers shifted multiply)
open Crypto.Poly1305.X86_64 (step_add_operand)
theorem write_headers (s : Cpu) (live : s.ms = none) :
    let t := execute BlobToKzgCommitment.X86_64.headers s
    t.regs = s.regs.set .rcx ((s.regs.get .rcx <<< 5)+37160#64) ∧
    t.mem = (s.mem.writeSize .q (s.regs.get .r8) (s.regs.get .rcx)).writeSize .q
      (s.regs.get .r8 + 8#64) ((s.regs.get .rcx <<< 5)+37160#64) ∧ t.rip = s.rip + 18#64 ∧ t.ms = none := by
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
  have finish : execute BlobToKzgCommitment.X86_64.headers s =
      step ⟨.mov .q (.mem {base := some .r8,disp := 8}) (.reg .rcx),4⟩ v := by
    simp only [BlobToKzgCommitment.X86_64.headers,execute,List.foldl_cons,List.foldl_nil,first]
    rfl
  dsimp only
  rw [finish,store_reg_q v .r8 .rcx 8 4 mid.2.2.2]
  simp only [mid.1,mid.2.1,mid.2.2.1,mid.2.2.2,Regs.get_set_same,Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rcx),
    BitVec.add_assoc]
  all_goals simp [u,BitVec.add_assoc] <;> rfl


def addCount (s : Cpu) := step ⟨.bin .add .q (.reg .rcx) (.imm 4096#64),7⟩ s

theorem count_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.imm 4096#64),7⟩ s =
      {s with regs := s.regs.set .rcx (s.regs.get .rcx + 4096#64), rip := s.rip + 7#64, flags := (addCount s).flags} := by
  unfold addCount
  rw [step_add_operand _ _ _ _ live rfl]
  simp [Cpu.readOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Poly1305.addWord_add]

def allocate := linearArgsOps.take 12

def allocated (s : Cpu) :=
  let idx := s.regs.get .r15
  let work := s.regs.get .r12
  let a := s.regs.set .rdi (work + ((idx - 1#64) * 144#64) + 524288#64)
  let b := a.set .rsi (s.regs.get .rbx + 589824#64)
  let c := b.set .rdx ((idx <<< 11) + s.regs.get .rbp)
  let d := c.set .rcx (4096#64 - (idx <<< 6))
  (d.set .r8 (work + 548864#64))

def partA := linearArgsOps.take 7
def partB := (linearArgsOps.drop 7).take 5
def partARegs (s : Cpu) :=
  let idx := s.regs.get .r15
  let work := s.regs.get .r12
  let a := s.regs.set .rdi (work + ((idx - 1#64) * 144#64) + 524288#64)
  let b := a.set .rsi (s.regs.get .rbx + 589824#64)
  b.set .rdx ((idx <<< 11) + s.regs.get .rbp)
def partBRegs (s : Cpu) :=
  (s.regs.set .rcx (4096#64 - (s.regs.get .r15 <<< 6))).set .r8 (s.regs.get .r12 + 548864#64)

theorem partA_effect (s : Cpu) (live : s.ms = none) :
    let t := execute partA s
    t.regs = partARegs s ∧ t.mem = s.mem ∧ t.rip = s.rip + 36#64 ∧ t.ms = none := by
  simp only [partA,linearArgsOps,List.take_succ_cons,List.take_zero,fromReg,execute,List.foldl_cons,List.foldl_nil]
  have moves (dst src : GPR) (v : Cpu) (h : v.ms = none) : step ⟨.mov .q (.reg dst) (.reg src),3⟩ v = {v with regs := v.regs.set dst (v.regs.get src), rip := v.rip + 3#64} := move_effect _ _ _ h
  rewrite [lea_q _ .rdi _ _ _ live,product_rdi_rdi_144 _ (by exact live),step_lea .q .rdi _ (by exact live) rfl,
    lea_q _ .rsi _ _ _ (by exact live),moves .rdx .r15 _ (by exact live),update11 _ (by exact live),
    step_add_reg_reg .q .rdx _ (by exact live)]
  simp (config := {decide := true}) [partARegs,Regs.get_set_ne,Regs.set_set_same,
    Value.writeView,Value.trunc_q,Cpu.readOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Flags.addResult,
    Ea.offset,Scale.toVal,Ea.addr,BitVec.add_assoc,Poly1305.addWord_add,live,BitVec.sub_eq_add_neg]

theorem partB_effect (s : Cpu) (live : s.ms = none) :
    let t := execute partB s
    t.regs = partBRegs s ∧ t.mem = s.mem ∧ t.rip = s.rip + 25#64 ∧ t.ms = none := by
  simp only [partB,linearArgsOps,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero,fromReg,execute,List.foldl_cons,List.foldl_nil]
  have moves (dst src : GPR) (v : Cpu) (h : v.ms = none) : step ⟨.mov .q (.reg dst) (.reg src),3⟩ v = {v with regs := v.regs.set dst (v.regs.get src), rip := v.rip + 3#64} := move_effect _ _ _ h
  rewrite [moves .rcx .r15 _ live,update6 _ (by exact live),update0 _ (by exact live),
    count_effect _ (by exact live),lea_q _ .r8 _ _ _ (by exact live)]
  simp (config := {decide := true}) [partBRegs,Regs.get_set_ne,Regs.set_set_same,
    Value.writeView,Value.trunc_q,Cpu.readOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Flags.addResult,
    Ea.offset,Scale.toVal,Ea.addr,BitVec.add_assoc,Poly1305.addWord_add,live,BitVec.sub_eq_add_neg]
  rw [BitVec.add_comm _ 4096#64]

theorem allocate_effect (s : Cpu) (live : s.ms = none) :
    let t := execute allocate s
    t.regs = allocated s ∧ t.mem = s.mem ∧ t.rip = s.rip + 61#64 ∧ t.ms = none := by
  have cut : allocate = partA ++ partB := by decide +kernel
  obtain ⟨r,m,p,l⟩ := partA_effect s live
  rw [cut,execute_append]
  obtain ⟨r',m',p',l'⟩ := partB_effect _ l
  simp (config := {decide := true}) [r',m',p',l',partBRegs,r,m,p,partARegs,allocated,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl

theorem linear_split : linearArgs =
    allocate ++ BlobToKzgCommitment.X86_64.headers ++ BlobToKzgCommitment.X86_64.arguments := by decide +kernel

theorem linearArgs_effect (s : Cpu) (live : s.ms = none) :
    let u := execute linearArgs s
    u.regs.get .rdi = s.regs.get .rbx + 589824#64 ∧
    u.regs.get .rsi = (s.regs.get .r15 <<< 11) + s.regs.get .rbp ∧
    u.regs.get .rdx = s.regs.get .r12 + 548864#64 ∧
    u.regs.get .rcx = s.regs.get .r12 + 548872#64 ∧
    u.regs.get .r8 = s.regs.get .r12 + ((s.regs.get .r15 - 1#64) * 144#64) + 524288#64 ∧
    u.rip = s.rip + 98#64 ∧
    u.mem = (s.mem.writeSize .q (s.regs.get .r12 + 548864#64) (4096#64 - (s.regs.get .r15 <<< 6))).writeSize .q
      (s.regs.get .r12 + 548872#64) (((4096#64 - (s.regs.get .r15 <<< 6)) <<< 5) + 37160#64) ∧
    u.regs.get .rsp = s.regs.get .rsp ∧
    u.ms = none ∧
    u.regs.get .rbx = s.regs.get .rbx ∧
    u.regs.get .rbp = s.regs.get .rbp ∧
    u.regs.get .r12 = s.regs.get .r12 ∧
    u.regs.get .r13 = s.regs.get .r13 ∧
    u.regs.get .r14 = s.regs.get .r14 ∧
    u.regs.get .r15 = s.regs.get .r15 := by
  rw [linear_split,execute_append,execute_append]
  obtain ⟨ar,am,ap,al⟩ := allocate_effect s live
  have h := write_headers (execute allocate s) al
  obtain ⟨regs,mem,pc,ok⟩ := h
  simp only [BlobToKzgCommitment.X86_64.arguments,execute,List.foldl_cons,List.foldl_nil] at regs mem pc ok ⊢
  rw [move_effect _ .r9 .rdi ok,move_effect _ .rdi .rsi (by exact ok),
    move_effect _ .rsi .rdx (by exact ok),move_effect _ .rdx .r8 (by exact ok),
    lea_q _ .rcx .r8 8 4 (by exact ok),move_effect _ .r8 .r9 (by exact ok)]
  simp only [execute] at ar am ap
  simp only [regs,mem,pc,ok,ar,am,ap]
  simp (config := {decide := true}) [allocated,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.Fk20.X86_64
