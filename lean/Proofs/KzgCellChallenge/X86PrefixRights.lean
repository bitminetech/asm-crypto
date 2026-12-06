import Proofs.KzgCellChallenge.X86Frame

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.Challenge.X86_64 (move_q move_imm_q store_imm_q lea_q load_rip_q)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (operandAccess dataAccesses)

theorem arguments_ready {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    (pc : s.rip = base + 14#64) (live : s.ms = none) (request : s.regs.get .rsi = c.request.base) :
    Ready c.authority s arguments := by
  have listed : c.request.request ∈ shared c.request (codeRegions image base c.cpu) := by
    simp [shared, RequestLayout.shared]
  let moves : List Instr := [⟨Op.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
    ⟨Op.mov .q (.reg .rbp) (.reg .rsi), 3⟩, ⟨Op.mov .q (.reg .r12) (.reg .rdx), 3⟩]
  let first := step moves[0] s
  let second := step moves[1] first
  let third := step moves[2] second
  let next := step (loadQ .r13 .rbp 0#64 4) third
  have firstMove := move_q s .rbx .rdi 3 live
  have firstLive : first.ms = none := congrArg Cpu.ms firstMove |>.trans live
  have secondMove := move_q first .rbp .rsi 3 firstLive
  have secondLive : second.ms = none := congrArg Cpu.ms secondMove |>.trans firstLive
  have thirdMove := move_q second .r12 .rdx 3 secondLive
  have thirdLive : third.ms = none := congrArg Cpu.ms thirdMove |>.trans secondLive
  have loaded := load_effect third .r13 .rbp 0#64 4 thirdLive
  have nextLive : next.ms = none := congrArg Cpu.ms loaded |>.trans thirdLive
  have firstPC : first.rip = base + 17#64 := by
    change (step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ s).rip = _
    rw [firstMove, pc]
    bv_omega
  have secondPC : second.rip = base + 20#64 := by
    change (step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ first).rip = _
    rw [secondMove, firstPC]
    bv_omega
  have thirdPC : third.rip = base + 23#64 := by
    change (step ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ second).rip = _
    rw [thirdMove, secondPC]
    bv_omega
  have nextPC : next.rip = base + 27#64 := by
    change (step (loadQ .r13 .rbp 0#64 4) third).rip = _
    rw [loaded, thirdPC]
    bv_omega
  have thirdReq : third.regs.get .rbp = c.request.base := by
    have moves₁ : first.regs.get .rsi = s.regs.get .rsi := by
      change (step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ s).regs.get .rsi = _
      rw [firstMove]
      simp [Regs.get_set_ne]
    have moves₂ : second.regs.get .rbp = first.regs.get .rsi := by
      change (step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ first).regs.get .rbp = _
      rw [secondMove]
      simp [Regs.get_set_same]
    change (step ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ second).regs.get .rbp = _
    rw [thirdMove]
    simpa [Regs.get_set_ne] using moves₂.trans (moves₁.trans request)
  have nextReq : next.regs.get .rbp = c.request.base := by
    change (step (loadQ .r13 .rbp 0#64 4) third).regs.get .rbp = _
    rw [loaded]
    simpa [Regs.get_set_ne] using thirdReq
  change Ready c.authority s (moves ++ [loadQ .r13 .rbp 0#64 4, loadQ .r14 .rbp 16#64 4])
  apply ready_none c (off := 14) pc (by decide) live rfl
  apply ready_none c (off := 17) firstPC (by decide) firstLive rfl
  apply ready_none c (off := 20) secondPC (by decide) secondLive rfl
  apply ready_read_word c (off := 23) thirdPC (by decide) thirdLive listed 0 (by change 8 ≤ 56; decide)
  · simp [observes, localAccesses, dataAccesses, operandAccess, loadQ, Size.bytes, Ea.addr, Ea.offset,
      thirdReq, RequestLayout.request]
  apply ready_read_word c (off := 27) nextPC (by decide) nextLive listed 16 (by change 24 ≤ 56; decide)
  · simp [observes, localAccesses, dataAccesses, operandAccess, loadQ, Size.bytes, Ea.addr, Ea.offset,
      nextReq, RequestLayout.request]
  · trivial

theorem count_ready {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    (pc : s.rip = base + 31#64) (live : s.ms = none) : Ready c.authority s countCode := by
  let firstOp := countCode[0]
  let secondOp := countCode[1]
  let first := step firstOp s
  let second := step secondOp first
  have effect1 := step_imulr .q .rax (.reg .r13) (some 48#64) live (by decide) (len := 4) rfl
  have firstLive : first.ms = none := congrArg Cpu.ms effect1 |>.trans live
  have effect2 := step_imulr .q .rcx (.reg .r14) (some 2112#64) firstLive (by decide) (len := 7) rfl
  have secondLive : second.ms = none := congrArg Cpu.ms effect2 |>.trans firstLive
  have firstPC : first.rip = base + 35#64 := by
    change (step ⟨.imulr .q .rax (.reg .r13) (some 48#64), 4⟩ s).rip = _
    rw [effect1, pc]
    bv_omega
  have secondPC : second.rip = base + 42#64 := by
    change (step ⟨.imulr .q .rcx (.reg .r14) (some 2112#64), 7⟩ first).rip = _
    rw [effect2, firstPC]
    bv_omega
  change Ready c.authority s (firstOp :: secondOp :: countCode.drop 2)
  apply ready_none c (off := 31) pc (by decide) live rfl
  apply ready_none c (off := 35) firstPC (by decide) firstLive rfl
  exact ready_none c (off := 42) secondPC (by decide) secondLive rfl trivial

end Crypto.Kzg.CellChallenge.X86_64
