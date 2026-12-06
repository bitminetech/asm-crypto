import Proofs.Ed25519PublicKey.X86SeedUpdateReturnedView

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 read64_write64)
open Crypto.ARM64.Imported (address_delta)

private def countStore : Instr := ⟨.mov .q (updateMem .rbx 64) (.reg .rax), 4⟩

private theorem descriptorSplit :
    updateDescriptorCode = updateDescriptorCode.take 8 ++ [countStore] := by decide +kernel

private structure CountStoreView (s out : Cpu) : Prop where
  live : out.ms = none
  ctx : out.regs.get .rbx = s.regs.get .rdi
  count : out.regs.get .rax = updateCountWord s + updateLengthWord s
  memory : out.mem = s.mem

open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)

private def countPreamble : List Instr :=
  [move .rbx .rdi, loadWord .rax .rsi 8#64 4, loadWord .r12 .rsi 16#64 4,
   ⟨.lea .q .rbp {base := some .rsi, index := some .rax}, 4⟩]

private def countCompute : List Instr :=
  [loadWord .rax .rbx 64#64 4, move .r13 .rax, ⟨.bin .and .q (.reg .r13) (.imm 127#64), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩]

set_option maxRecDepth 8192 in
private theorem countPreamble_view (s : Cpu) (live : s.ms = none) :
    let inter := run countPreamble s
    inter.ms = none ∧ inter.regs.get .rbx = s.regs.get .rdi ∧
      inter.regs.get .r12 = updateLengthWord s ∧ inter.mem = s.mem := by
  simp only [countPreamble, run, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ _ _ live]
  rw [load_word_effect _ .rax .rsi 8#64 4 (by exact live)]
  rw [load_word_effect _ .r12 .rsi 16#64 4 (by exact live)]
  rw [step_lea .q .rbp {base := some .rsi, index := some .rax} (by exact live) rfl]
  simp [Cpu.getReg, Cpu.setReg, Value.writeView_q, Value.trunc_q, Ea.addr, Ea.offset, Scale.toVal,
    Regs.get_set_same, Regs.get_set_ne, live, updateLengthWord]

set_option maxRecDepth 8192 in
private theorem countCompute_view (s : Cpu) (live : s.ms = none) :
    let out := run countCompute s
    out.ms = none ∧ out.regs.get .rbx = s.regs.get .rbx ∧
      out.regs.get .rax = s.mem.readSize .q (s.regs.get .rbx + 64#64) + s.regs.get .r12 ∧ out.mem = s.mem := by
  simp only [countCompute, run, List.foldl_cons, List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live, move_effect _ _ _ (by exact live)]
  rw [step_and_reg_op .q .r13 false (.imm 127#64) (by exact live) rfl]
  rw [step_add_reg_reg .q .rax .r12 (by exact live)]
  simp [Cpu.getReg, Cpu.setReg, Value.writeView_q, Value.trunc_q, Regs.get_set_same,
    Regs.get_set_ne, Flags.addResult, live]

set_option maxRecDepth 8192 in
private theorem countStoreArgs (s : Cpu) (live : s.ms = none) :
    CountStoreView s (run (updateDescriptorCode.take 8) s) := by
  let ready := run countPreamble s
  have p := countPreamble_view s live
  have q := countCompute_view ready p.1
  have split : updateDescriptorCode.take 8 = countPreamble ++ countCompute := by decide +kernel
  have out : run (updateDescriptorCode.take 8) s = run countCompute ready := by
    rw [split, run, List.foldl_append]
    rfl
  rw [out]
  refine ⟨q.1, q.2.1.trans p.2.1, ?_, q.2.2.2.trans p.2.2.2⟩
  rw [q.2.2.1, show ready.regs.get .rbx = _ from p.2.1, show ready.regs.get .r12 = _ from p.2.2.1,
    show ready.mem = _ from p.2.2.2]
  rfl

private theorem storeCount_effect (s : Cpu) (live : s.ms = none) :
    (step countStore s).mem = s.mem.writeSize .q (s.regs.get .rbx + 64#64) (s.regs.get .rax) := by
  simp [countStore, updateMem, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc_q]

set_option maxRecDepth 8192 in
theorem updateDescriptor_memory (s : Cpu) (live : s.ms = none) :
    (run updateDescriptorCode s).mem =
      s.mem.writeSize .q (s.regs.get .rdi + 64#64) (updateCountWord s + updateLengthWord s) := by
  have shape : run updateDescriptorCode s = step countStore (run (updateDescriptorCode.take 8) s) := by
    conv_lhs => rw [descriptorSplit]
    rw [run, List.foldl_append]
    rfl
  have view := countStoreArgs s live
  rw [shape, storeCount_effect _ view.live, view.ctx, view.count, view.memory]

set_option maxRecDepth 8192 in
theorem updateDescriptor_newCount (s : Cpu) (live : s.ms = none)
    (zero : updateCountWord s = 0#64) (length : updateLengthWord s = 32#64) :
    (run updateDescriptorCode s).mem.readSize .q (s.regs.get .rdi + 64#64) = 32#64 := by
  rw [updateDescriptor_memory s live, zero, length, BitVec.zero_add, read64_write64]

end Crypto.Ed25519.PublicKey.X86_64
