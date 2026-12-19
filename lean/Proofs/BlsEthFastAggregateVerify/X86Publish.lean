import Proofs.BlsEthFastAggregateVerify.X86Scan
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Empty

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read byteView_read64)


def header : List Instr :=
  [⟨.bin .cmp .b (.mem {base := some .rdx}) (.imm 0xc0),3⟩,⟨.jcc .ne 64#64,2⟩]
def testTail : List Instr := [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩]
def publish : List Instr :=
  [⟨.setcc .e (.reg .rax),3⟩,⟨.movx .zero .d .b .rax (.reg .rax),3⟩,
   ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩]

theorem block_shape (adx : Bool) :
    ((code adx).drop 24).take 22 = header ++ tailScan ++ testTail ++ publish := by
  cases adx <;> decide +kernel

open Crypto.BlsPairingCheck.X86_64

theorem publish_effect (s : Cpu) (live : s.ms = none) :
    let t := execute publish s
    t.rip = s.rip + 9#64 ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    byteView t.mem = (byteView s.mem).write64 (s.regs.get .r8) (if s.flags.zf then 1 else 0) := by
  dsimp only
  have val : (execute (publish.take 2) s).regs.get .rax = (if s.flags.zf then 1 else 0) :=
    Crypto.BlsPairingCheck.X86_64.flag_value s live
  let u := execute (publish.take 2) s
  have facts : u.ms = none ∧ u.regs.get .rsp = s.regs.get .rsp ∧ u.rip = s.rip + 6#64 ∧
      u.mem = s.mem ∧ u.regs.get .r8 = s.regs.get .r8 := by
    simp only [u,publish,List.take_succ_cons,List.take_zero,execute,List.foldl_cons,List.foldl_nil]
    rw [step_setcc_reg .e .rax live,step_movx .zero .d .b .rax .rax (by exact live)]
    exact ⟨live,rfl,by simp [BitVec.add_assoc],rfl,rfl⟩
  change u.regs.get .rax = _ at val
  change let t := X86.step ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩ u
         t.rip = _ ∧ t.ms = none ∧ t.regs.get .rsp = _ ∧ byteView t.mem = _
  rw [step_mov_mem_reg .q _ .rax facts.1 rfl]
  refine ⟨?_,facts.1,facts.2.1,?_⟩
  · simp [facts.2.2.1,BitVec.add_assoc]
  · simp (config := {decide := true}) [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc_q,val,facts.2.2.2.1,
      facts.2.2.2.2,Crypto.X86_64.byteView_write64]

#print axioms block_shape
#print axioms publish_effect

end Crypto.BlsEthFastAggregateVerify.X86_64.Empty
