import Proofs.AES128CTR.X86SchedulePack
import Proofs.AES128CTR.X86EncryptTranspose

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def scheduleStaged (s : Cpu) : Cpu := execute schedulePackCode s
def enterScheduleSlot (s : Cpu) : Cpu := step scheduleForwardCall (step scheduleForwardArgs (scheduleStaged s))
def executeScheduleRound (s : Cpu) : Cpu := execute scheduleLatch (executeBitslice (enterScheduleSlot s))

private theorem schedule_forward_args (s : Cpu) (live : s.ms = none) :
    let out := step scheduleForwardArgs s
    out.regs = s.regs.set .rsi (s.rip + 7#64 + 0x131d#64) ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 7#64 := by
  dsimp only
  rw [scheduleForwardArgs, bitslice_direction_argument_effect s _ live]
  exact ⟨rfl, rfl, live, rfl⟩

private theorem schedule_pc_plus (base : Val) (offset delta : Nat) :
    expandPC base offset + BitVec.ofNat 64 delta = expandPC base (offset + delta) := by
  rw [expandPC, expandPC, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

set_option maxRecDepth 8192 in
theorem schedule_call_effect (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = expandPC base 0x113) (target : canonical (encryptBitslicePC base) = true) :
    let out := enterScheduleSlot s
    let staged := scheduleStaged s
    EncryptCallEffect staged out (expandPC base 0x158) (encryptBitslicePC base) ∧
    out.regs.get .rdi = scheduleSlot s ∧ out.regs.get .rsi = bitsliceDirectionAddress base false ∧
    (∀ r, r ≠ .rsi → r ≠ .rsp → out.regs.get r = staged.regs.get r) := by
  let staged := scheduleStaged s
  let args := step scheduleForwardArgs staged
  obtain ⟨_, slot, _, stagePC, active⟩ := stage_schedule_round_effect s live
  obtain ⟨registers, memory, running, cursor⟩ := schedule_forward_args staged active
  have atCall : args.rip = expandPC base 0x153 := by
    rw [cursor, show staged.rip = _ from stagePC, pc, BitVec.add_assoc]
    exact schedule_pc_plus base 0x113 64
  have resume : args.rip + 5#64 = expandPC base 0x158 := by rw [atCall]; exact schedule_pc_plus base 0x153 5
  have dest : args.rip + 5#64 + 0x1a8#64 = encryptBitslicePC base := by
    rw [resume, expandPC, encryptBitslicePC, BitVec.add_assoc]
    rfl
  obtain ⟨entry, sp, mem, ok, keep⟩ := aes_direct_call_effect args 0x1a8#64 running (by rwa [dest])
  have oldStack : args.regs.get .rsp = staged.regs.get .rsp := by
    rw [registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rsp)]
  dsimp only [enterScheduleSlot, scheduleForwardCall]
  refine ⟨⟨entry.trans dest, ?_, ?_, ok⟩, ?_, ?_, ?_⟩
  · rw [sp, oldStack]
    rfl
  · rw [mem, memory, oldStack, resume]
    rfl
  · rw [keep .rdi (by decide), registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rdi)]
    exact slot
  · rw [keep .rsi (by decide), registers, Regs.get_set_same,
      show staged.rip = _ from stagePC, pc]
    change base + BitVec.ofNat 64 (expandOffset + 0x113) + 57#64 + 7#64 + 0x131d#64 =
      base + BitVec.ofNat 64 (literalsOffset + 152)
    simp only [BitVec.add_assoc]
    congr 1
  · intro r a b
    rw [keep r b, registers, Regs.get_set_ne _ _ _ _ a.symm]

private theorem next_index (n : Fin 11) :
    Flags.addResult .q (BitVec.ofNat 64 n.val) 1#64 = BitVec.ofNat 64 (n.val + 1) := by fin_cases n <;> decide +kernel

private theorem schedule_continue (n : Fin 11) (flags : Flags) :
    Cc.b.eval (Flags.sub .q (BitVec.ofNat 64 (n.val + 1)) 11#64 flags) = decide (n.val + 1 < 11) := by
  fin_cases n <;> simp [Cc.eval, Flags.sub, Flags.subResult, Flags.subCF, Flags.fromResult, Value.trunc_q, Value.uval]

theorem schedule_latch_effect (base : Val) (s : Cpu) (n : Fin 11) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 n.val)
    (pc : s.rip = expandPC base 0x158) (loop : canonical (expandPC base 0x113) = true) :
    let out := execute scheduleLatch s
    out.regs = s.regs.set .r12 (BitVec.ofNat 64 (n.val + 1)) ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = expandPC base (if n.val + 1 < 11 then 0x113 else 0x161) := by
  let next := BitVec.ofNat 64 (n.val + 1)
  let tested : Cpu := {s with
    regs := s.regs.set .r12 next
    flags := Flags.sub .q next 11#64 (Flags.inc .q (BitVec.ofNat 64 n.val) s.flags)
    rip := s.rip + 7#64}
  have test : execute (scheduleLatch.take 2) s = tested := by
    change step ⟨.bin .cmp .q (.reg .r12) (.imm 11#64), 4⟩ (step ⟨.un .inc .q (.reg .r12), 3⟩ s) = _
    rw [step_inc_reg _ _ live, step_cmp_reg_imm _ _ _ (by exact live)]
    simp [Cpu.getReg, Value.writeView_q, Value.trunc_q, index, next_index, next, tested, BitVec.add_assoc]
  have jump : tested.rip + 2#64 + (-78#64) = expandPC base 0x113 := by
    change s.rip + 7#64 + 2#64 + (-78#64) = _
    rw [pc, expandPC, expandPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have fall : tested.rip + 2#64 = expandPC base 0x161 := by
    change s.rip + 7#64 + 2#64 = _
    rw [pc, expandPC, expandPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  dsimp only
  have shape : execute scheduleLatch s =
      step ⟨.jcc .b (-78#64), 2⟩ (execute (scheduleLatch.take 2) s) := rfl
  rw [shape, test, step_jcc _ _ (show tested.ms = none from live) (fun _ => by rw [jump]; exact loop)]
  rw [show Cc.b.eval tested.flags = decide (n.val + 1 < 11) from schedule_continue n _]
  by_cases more : n.val + 1 < 11
  · simp only [more, decide_true, if_true]
    exact ⟨rfl, rfl, live, jump⟩
  · simp [more, fall, tested, next, live]

structure ScheduleRoundAccess (base : Val) (s : Cpu) : Prop where
  transpose : EncryptBitsliceAccess base (enterScheduleSlot s) false
  bitTarget : canonical (encryptBitslicePC base) = true
  afterCall : canonical (expandPC base 0x158) = true
  repeatSlot : canonical (expandPC base 0x113) = true
  slotOutsideCall : ∀ i j : Fin 8,
    8 ≤ (laneAddress (scheduleSlot s) i + BitVec.ofNat 64 j.val - encryptCallStack (scheduleStaged s)).toNat

structure ScheduleRoundProgress (base : Val) (s out : Cpu) (n : Fin 11) : Prop where
  data : encryptReadPlanes out (scheduleSlot s) = bitslice (scheduleRawLanes s)
  index : out.regs.get .r12 = BitVec.ofNat 64 (n.val + 1)
  stack : out.regs.get .rsp = s.regs.get .rsp
  schedule : out.regs.get .rbp = s.regs.get .rbp
  cursor : out.rip = expandPC base (if n.val + 1 < 11 then 0x113 else 0x161)
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  frame : ∀ p, EncryptTransposeFootprint s (scheduleSlot s) p → out.mem.read p = s.mem.read p

attribute [local irreducible] execute executeBitslice

set_option maxRecDepth 8192 in
theorem schedule_round_effect (base : Val) (s : Cpu) (n : Fin 11) (live : s.ms = none)
    (pc : s.rip = expandPC base 0x113) (count : s.regs.get .r12 = BitVec.ofNat 64 n.val)
    (access : ScheduleRoundAccess base s) : ScheduleRoundProgress base s (executeScheduleRound s) n := by
  let staged := scheduleStaged s
  let called := enterScheduleSlot s
  let packed := executeBitslice called
  let out := executeScheduleRound s
  obtain ⟨memory, _, stageRegs, _, _⟩ := stage_schedule_round_effect s live
  obtain ⟨call, data, _, kept⟩ := schedule_call_effect base s live pc access.bitTarget
  obtain ⟨value, resume, sp, active, nonvolatile, preserved⟩ :=
    encrypt_bitslice_call base staged called (scheduleSlot s) (expandPC base 0x158) false call data
      access.transpose access.afterCall access.slotOutsideCall
  have valid : canonical (called.mem.readSize .q (called.regs.get .rsp)) = true := by rw [call.link]; exact access.afterCall
  obtain ⟨_, _, _, r12, _, _, _, _, _, packedStatus⟩ := bitslice_leaf_effect called base call.live call.pc
    access.transpose.branches access.transpose.literals access.transpose.workspace valid
  have old (r : GPR) (a : r ≠ .rax) (b : r ≠ .rcx) (c : r ≠ .rdx) (d : r ≠ .rdi) :
      staged.regs.get r = s.regs.get r := stageRegs r a b c d
  have current : packed.regs.get .r12 = BitVec.ofNat 64 n.val := r12.trans
    ((kept _ (by decide) (by decide)).trans ((old _ (by decide) (by decide) (by decide) (by decide)).trans count))
  obtain ⟨regs, body, running, cursor⟩ := schedule_latch_effect base packed n active current resume access.repeatSlot
  have stored : encryptReadPlanes staged (scheduleSlot s) = scheduleRawLanes s := by
    funext i
    unfold encryptReadPlanes
    rw [show staged.mem = _ from memory, read_lane_written, if_pos (List.mem_finRange i)]
  have finalRegs : out.regs = packed.regs.set .r12 (BitVec.ofNat 64 (n.val + 1)) := regs
  have finalMem : out.mem = packed.mem := body
  have enteredSP := old .rsp (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, cursor, running, ?_, ?_⟩
  · have same : encryptReadPlanes out (scheduleSlot s) = encryptReadPlanes packed (scheduleSlot s) := by
      unfold encryptReadPlanes
      rw [finalMem]
    have encrypted : encryptReadPlanes packed (scheduleSlot s) = bitslice (encryptReadPlanes staged (scheduleSlot s)) := value
    exact same.trans (encrypted.trans (congrArg bitslice stored))
  · rw [finalRegs, Regs.get_set_same]
  · rw [finalRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ GPR.rsp)]
    exact sp.trans enteredSP
  · rw [finalRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ GPR.rbp)]
    exact (nonvolatile .rbp (Or.inr rfl)).trans ((kept _ (by decide) (by decide)).trans
      (old _ (by decide) (by decide) (by decide) (by decide)))
  · rw [finalRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ GPR.rax)]
    exact packedStatus
  · intro p outside
    have prefixFrame : staged.mem.read p = s.mem.read p := by
      rw [show staged.mem = _ from memory]
      exact lane_stores_outside _ _ _ _ _ outside.buffer
    have protect : EncryptTransposeFootprint staged (scheduleSlot s) p :=
      ⟨outside.buffer, by rw [enteredSP]; exact outside.stack⟩
    rw [finalMem]
    exact (preserved p protect).trans prefixFrame

end Crypto.AES128CTR.X86_64
