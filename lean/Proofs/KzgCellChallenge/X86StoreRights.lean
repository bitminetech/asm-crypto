import Proofs.KzgCellChallenge.X86PrefixRights

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.Challenge.X86_64 (store_imm_q move_q move_imm_q load_rip_q lea_q)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

abbrev PrefixStep (c : Cpu) (s : Cpu) (base : Val) (offset : Nat) :=
  s.rip = base + BitVec.ofNat 64 offset ∧ s.ms = none ∧ s.regs.get .r12 = c.regs.get .rdx

theorem advance (base : Val) (off len : Nat) {rip : Val} (pc : rip = base + BitVec.ofNat 64 off) :
    rip + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
  rw [pc, BitVec.ofNat_add, BitVec.add_assoc]

theorem ready_store {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    (state : PrefixStep c.cpu s base off) (offset len : Nat) (source : GPR)
    (fits : off + len ≤ 299) (room : offset + 8 ≤ 72) {rest : List Instr}
    (next : PrefixStep c.cpu (step (storeQ .r12 source (BitVec.ofNat 64 offset) len) s) base (off + len) →
      Ready c.authority (step (storeQ .r12 source (BitVec.ofNat 64 offset) len) s) rest) :
    Ready c.authority s (storeQ .r12 source (BitVec.ofNat 64 offset) len :: rest) := by
  let work := c.args.work (c.cpu.regs.get .rdx)
  have target : work ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) :=
    by simp [work, exclusive]
  have safe : offset + 8 ≤ work.bytes := by change _ ≤ workExtent _ _; unfold workExtent inputExtent; omega
  have effect := store_effect s .r12 source (BitVec.ofNat 64 offset) len state.2.1
  have follow : PrefixStep c.cpu (step (storeQ .r12 source (BitVec.ofNat 64 offset) len) s) base (off + len) := by
    rw [effect]
    exact ⟨advance base off len state.1, state.2⟩
  refine ready_write_word c state.1 fits state.2.1 target offset safe ?_ (next follow)
  simp [observes, localAccesses, dataAccesses, operandAccess, storeQ, Size.bytes, Ea.addr, Ea.offset,
    state.2.2, work, Inputs.work, workspace]

def immediateStore (offset : Nat) (word : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .r12, disp := BitVec.ofNat 64 offset}) (.imm word), len⟩

theorem ready_store_value {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    (state : PrefixStep c.cpu s base off) (offset len : Nat) (word : Val)
    (fits : off + len ≤ 299) (room : offset + 8 ≤ 72) :
    Ready c.authority s [immediateStore offset word len] := by
  let work := c.args.work (c.cpu.regs.get .rdx)
  have target : work ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) :=
    by simp [work, exclusive]
  have safe : offset + 8 ≤ work.bytes := by change _ ≤ workExtent _ _; unfold workExtent inputExtent; omega
  refine ready_write_word c state.1 fits state.2.1 target offset safe ?_ trivial
  simp [observes, localAccesses, dataAccesses, operandAccess, immediateStore, Size.bytes, Ea.addr, Ea.offset,
    state.2.2, work, Inputs.work, workspace]

theorem ready_add_rax {image : Image} {base : Val} (c : Invocation image base) {s : Cpu} {off : Nat}
    (state : PrefixStep c.cpu s base off) (word : Val) (fits : off + 4 ≤ 299) {rest : List Instr}
    (next : PrefixStep c.cpu (step ⟨.bin .add .q (.reg .rax) (.imm word), 4⟩ s) base (off + 4) →
      Ready c.authority (step ⟨.bin .add .q (.reg .rax) (.imm word), 4⟩ s) rest) :
    Ready c.authority s (⟨.bin .add .q (.reg .rax) (.imm word), 4⟩ :: rest) := by
  have effect := add_imm_q s .rax word state.2.1
  have follow : PrefixStep c.cpu (step ⟨.bin .add .q (.reg .rax) (.imm word), 4⟩ s) base (off + 4) := by
    rw [effect]
    exact ⟨advance base off 4 state.1, state.2.1,
      (Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)).trans state.2.2⟩
  exact ready_none c state.1 fits state.2.1 rfl (next follow)

theorem stores_ready {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    (state : PrefixStep c.cpu s base 47) : Ready c.authority s countStores := by
  change Ready c.authority s [storeQ .r12 .rax 16#64 5, ⟨.bin .add .q (.reg .rax) (.imm 24#64), 4⟩,
    storeQ .r12 .rax 0#64 4, immediateStore 8 24#64 9]
  refine ready_store c state 16 5 .rax (by decide) (by decide) (?_)
  intro st
  refine ready_add_rax c st 24#64 (by decide) (?_)
  intro next
  refine ready_store c next 0 4 .rax (by decide) (by decide) (?_)
  exact fun last => ready_store_value c last 8 9 24#64 (by decide) (by decide)

end Crypto.Kzg.CellChallenge.X86_64
