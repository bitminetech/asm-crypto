import Proofs.KzgCellChallenge.X86StoreRights

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.Challenge.X86_64 (load_rip_q move_q move_imm_q lea_q)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def domainLoad (disp : Val) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {ripRel := true, disp := disp}), 7⟩

theorem ready_domain_load {image : Image} {base : Val} (c : Invocation image base) {s : Cpu} {off : Nat}
    (state : PrefixStep c.cpu s base off) (slot : Nat) (disp : Val)
    (fits : off + 7 ≤ 299) (room : slot + 8 ≤ 16)
    (address : s.rip + 7#64 + disp = (domainRegion base).base + BitVec.ofNat 64 slot) {rest : List Instr}
    (next : PrefixStep c.cpu (step (domainLoad disp) s) base (off + 7) →
      Ready c.authority (step (domainLoad disp) s) rest) :
    Ready c.authority s (domainLoad disp :: rest) := by
  have loaded := load_rip_q s .rax disp state.2.1
  have later : PrefixStep c.cpu (step (domainLoad disp) s) base (off + 7) := by
    change PrefixStep c.cpu (step ⟨.mov .q (.reg .rax) (.mem {ripRel := true, disp := disp}), 7⟩ s) base (off + 7)
    rw [loaded]
    exact ⟨advance base off 7 state.1, state.2.1,
      (Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)).trans state.2.2⟩
  refine ready_read_word c state.1 fits state.2.1 (r := domainRegion base) (by simp [shared, codeRegions])
    slot (by exact room) ?_ (next later)
  simp [observes, localAccesses, dataAccesses, operandAccess, domainLoad, Size.bytes, Ea.addr, Ea.offset, address]

theorem ready_imm_rax {image : Image} {base : Val} (c : Invocation image base) {s : Cpu} {off len : Nat}
    (state : PrefixStep c.cpu s base off) (word : Val) (fits : off + len ≤ 299) {rest : List Instr}
    (next : PrefixStep c.cpu (step ⟨.mov .q (.reg .rax) (.imm word), len⟩ s) base (off + len) →
      Ready c.authority (step ⟨.mov .q (.reg .rax) (.imm word), len⟩ s) rest) :
    Ready c.authority s (⟨.mov .q (.reg .rax) (.imm word), len⟩ :: rest) := by
  have effect := move_imm_q s .rax word len state.2.1
  have later : PrefixStep c.cpu (step ⟨.mov .q (.reg .rax) (.imm word), len⟩ s) base (off + len) := by
    rw [effect]
    exact ⟨advance base off len state.1, state.2.1,
      (Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)).trans state.2.2⟩
  exact ready_none c state.1 fits state.2.1 rfl (next later)

theorem ready_move_rax {image : Image} {base : Val} (c : Invocation image base) {s : Cpu} {off : Nat}
    (state : PrefixStep c.cpu s base off) (reg : GPR) (fits : off + 3 ≤ 299) {rest : List Instr}
    (next : PrefixStep c.cpu (step ⟨.mov .q (.reg .rax) (.reg reg), 3⟩ s) base (off + 3) →
      Ready c.authority (step ⟨.mov .q (.reg .rax) (.reg reg), 3⟩ s) rest) :
    Ready c.authority s (⟨.mov .q (.reg .rax) (.reg reg), 3⟩ :: rest) := by
  have effect := move_q s .rax reg 3 state.2.1
  have later : PrefixStep c.cpu (step ⟨.mov .q (.reg .rax) (.reg reg), 3⟩ s) base (off + 3) := by
    rw [effect]
    exact ⟨advance base off 3 state.1, state.2.1,
      (Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)).trans state.2.2⟩
  exact ready_none c state.1 fits state.2.1 rfl (next later)

theorem ready_reverse {image : Image} {base : Val} (c : Invocation image base) {s : Cpu} {off : Nat}
    (state : PrefixStep c.cpu s base off) (fits : off + 3 ≤ 299) {rest : List Instr}
    (next : PrefixStep c.cpu (step reverseOp s) base (off + 3) → Ready c.authority (step reverseOp s) rest) :
    Ready c.authority s (reverseOp :: rest) := by
  have effect := bswap_step s state.2.1
  have later : PrefixStep c.cpu (step reverseOp s) base (off + 3) := by
    change PrefixStep c.cpu (step ⟨.bswap .q .rax, 3⟩ s) base (off + 3)
    rw [effect]
    exact ⟨advance base off 3 state.1, state.2.1,
      (Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)).trans state.2.2⟩
  exact ready_none c state.1 fits state.2.1 rfl (next later)

theorem fixed_ready {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    (state : PrefixStep c.cpu s base 69) : Ready c.authority s (domainCode.take 8) := by
  change Ready c.authority s [domainLoad 0x210c#64, storeQ .r12 .rax 24#64 5,
    domainLoad 0x2108#64, storeQ .r12 .rax 32#64 5,
    ⟨.mov .q (.reg .rax) (.imm 0x0010000000000000#64), 10⟩, storeQ .r12 .rax 40#64 5,
    ⟨.mov .q (.reg .rax) (.imm 0x4000000000000000#64), 10⟩, storeQ .r12 .rax 48#64 5]
  have lo : s.rip + 7#64 + 0x210c#64 = (domainRegion base).base + BitVec.ofNat 64 0 := by
    rw [state.1, domainRegion, BitVec.add_assoc, BitVec.add_assoc]
    bv_omega
  refine ready_domain_load c state 0 _ (by decide) (by decide) lo ?_
  intro a
  refine ready_store c a 24 5 .rax (by decide) (by decide) ?_
  intro b
  have hiAddress (t : Cpu) (pc : t.rip = base + 81#64) :
      t.rip + 7#64 + 0x2108#64 = (domainRegion base).base + BitVec.ofNat 64 8 := by
    rw [pc, domainRegion, BitVec.add_assoc, BitVec.add_assoc]
    bv_omega
  have hi := hiAddress _ b.1
  refine ready_domain_load c b 8 _ (by decide) (by decide) hi ?_
  intro d
  refine ready_store c d 32 5 .rax (by decide) (by decide) ?_
  intro e
  refine ready_imm_rax c e _ (by decide) ?_
  intro f
  refine ready_store c f 40 5 .rax (by decide) (by decide) ?_
  intro g
  refine ready_imm_rax c g _ (by decide) ?_
  intro h
  exact ready_store c h 48 5 .rax (by decide) (by decide) (fun _ => trivial)

theorem domain_counts_ready {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    (state : PrefixStep c.cpu s base 123) : Ready c.authority s (domainCode.drop 8) := by
  change Ready c.authority s [⟨.mov .q (.reg .rax) (.reg .r13), 3⟩, reverseOp, storeQ .r12 .rax 56#64 5,
    ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩, reverseOp, storeQ .r12 .rax 64#64 5]
  refine ready_move_rax c state .r13 (by decide) ?_
  intro a
  refine ready_reverse c a (by decide) ?_
  intro b
  refine ready_store c b 56 5 .rax (by decide) (by decide) ?_
  intro d
  refine ready_move_rax c d .r14 (by decide) ?_
  intro e
  refine ready_reverse c e (by decide) ?_
  intro f
  exact ready_store c f 64 5 .rax (by decide) (by decide) (fun _ => trivial)

end Crypto.Kzg.CellChallenge.X86_64
