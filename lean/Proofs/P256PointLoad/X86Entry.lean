import Proofs.P256PointLoad.Decode
import Proofs.HMACSHA256.X86Return
import Proofs.KzgCellIndices.X86Steps

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveCode returnCode)

set_option maxRecDepth 14000
set_option maxHeartbeats 6200000

def enter : List Instr := saveCode .finish

def setup : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩,
    ⟨.lea .q .r15 {ripRel := true, disp := 0x15fa#64}, 7⟩, ⟨.mov .d (.reg .rax) (.imm 5), 5⟩]

def tagCompare : Instr := ⟨.bin .cmp .b (.mem (fromReg .rbp)) (.imm 4), 4⟩

def tagBranch : Instr := ⟨.jcc .ne 0x1c1#64, 6⟩

def testTag : List Instr := [tagCompare, tagBranch]

def leave : List Instr := returnCode 136#64 7

private def decodedSlice (i count : Nat) :=
  ((PointLoadImage.X86_64.instructions.drop i).take count).mapM decodeChunk

theorem entry_images : decodedSlice 0 7 = some enter ∧ decodedSlice 7 4 = some setup ∧
    decodedSlice 11 2 = some testTag ∧ decodedSlice (PointLoadImage.X86_64.instructions.length - 8) 8 = some leave := by
  decide +kernel

structure Setup (s t : Cpu) : Prop where
  input : t.regs.get .rbp = s.regs.get .rdi
  output : t.regs.get .rbx = s.regs.get .rsi
  pool : t.regs.get .r15 = s.rip + 0x1607#64
  code : t.regs.get .rax = 5#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip + 18#64
  live : t.ms = none

private def afterMove (s : Cpu) (dst src : GPR) : Cpu :=
  {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64}

private theorem setup_move (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s = afterMove s dst src := by
  simp [afterMove, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

private def afterPool (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .r15 (s.rip + 0x1601#64), rip := s.rip + 7#64}

private theorem setup_pool (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .r15 {ripRel := true, disp := 0x15fa#64}, 7⟩ s = afterPool s := by
  simp [afterPool, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

private def afterStatus (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax 5#64, rip := s.rip + 5#64}

private theorem setup_status (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 5), 5⟩ s = afterStatus s := by
  simp [afterStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc,
    show Size.d.mask = 0xffffffff#64 from rfl]

theorem setup_effect (s : Cpu) (live : s.ms = none) : Setup s (execute setup s) := by
  simp only [setup, execute, List.foldl_cons, List.foldl_nil, setup_move _ _ _ live]
  have second : step ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩ (afterMove s .rbx .rsi) = _ :=
    setup_move (afterMove s .rbx .rsi) .rbp .rdi live
  let moved := afterMove (afterMove s .rbx .rsi) .rbp .rdi
  have movedLive : moved.ms = none := live
  have poolLive : (afterPool moved).ms = none := live
  rw [second, setup_pool moved movedLive, setup_status (afterPool moved) poolLive]
  constructor <;> simp (config := {decide := true}) [moved, afterMove, afterPool, afterStatus, Regs.get_set_ne,
    BitVec.add_assoc, live]

private def tagFlags (s : Cpu) : Flags :=
  Flags.sub .b (s.mem.readSize .b (s.regs.get .rbp)) 4#64 s.flags

private theorem tag_compare (s : Cpu) (live : s.ms = none) :
    step tagCompare s = {s with flags := tagFlags s, rip := s.rip + 4#64} := by
  unfold tagCompare
  rw [step_cmp_mem_imm _ _ _ live rfl]
  simp [tagFlags, Ea.addr, Ea.offset, fromReg, Value.trunc, show Size.b.mask = 255#64 from rfl]

private theorem narrow_mask (value : BitVec 64) :
    (value - 4#64 &&& 255#64 &&& 255#64 == 0#64) = decide (value.setWidth 8 = 4#8) := by
  let difference := value - 4#64
  have lowered : difference.setWidth 8 = value.setWidth 8 - 4#8 := by
    dsimp only [difference]
    rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide : 8 ≤ 64), BitVec.sub_eq_add_neg]
    rfl
  have mask : difference &&& 255#64 &&& 255#64 = (difference.setWidth 8).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.and_assoc, BitVec.and_self, BitVec.toNat_and, BitVec.toNat_setWidth]
    rw [show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 8)) (by decide : 2 ^ 8 < 2 ^ 64))).symm
  change (difference &&& 255#64 &&& 255#64 == 0#64) = _
  rw [mask, lowered]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro zero
    have narrow := congrArg (BitVec.setWidth 8) zero
    have reduced : value.setWidth 8 - 4#8 = 0#8 := by
      simpa [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64)] using narrow
    bv_omega
  · intro eq
    rw [eq]
    rfl

private theorem tag_set (value : Val) (old : Flags) :
    Cc.ne.eval (Flags.sub .b value 4#64 old) = decide (value.setWidth 8 ≠ 4#8) := by
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc,
    show Size.b.mask = 255#64 from rfl, narrow_mask]

structure TagDecision (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.mem.read (s.regs.get .rbp) = 4#8 then 10#64 else 459#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem tag_decision (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 459#64) = true) :
    TagDecision s (execute testTag s) := by
  let mid : Cpu := {s with flags := tagFlags s, rip := s.rip + 4#64}
  have cmp : step tagCompare s = mid := tag_compare s live
  change TagDecision s (step tagBranch (step tagCompare s))
  rw [cmp, tagBranch]
  have midLive : mid.ms = none := live
  have branchTarget : canonical (mid.rip + 6#64 + 449#64) = true := by
    change canonical (s.rip + 4#64 + 6#64 + 449#64) = true
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target
  rw [step_jcc _ _ midLive (fun _ => branchTarget)]
  have predicate : Cc.ne.eval mid.flags = decide (s.mem.read (s.regs.get .rbp) ≠ 4#8) := by
    change Cc.ne.eval (tagFlags s) = _
    rw [tagFlags, tag_set]
    simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64)]
  rw [predicate]
  by_cases tag : s.mem.read (s.regs.get .rbp) = 4#8 <;> constructor <;>
    simp [live, tag, mid, BitVec.add_assoc]

end Crypto.P256.PointLoad.X86_64
