import Proofs.Secp256k1LiftX.X86Linked
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return
import Proofs.KzgCellIndices.X86Steps

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveCode returnCode)

set_option maxRecDepth 14000
set_option maxHeartbeats 6200000

def enter : List Instr := Crypto.Poly1305.X86_64.callerEnter 200#64 7

def setup : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩,
    ⟨.lea .q .r15 {ripRel := true, disp := 4922#64}, 7⟩, ⟨.mov .d (.reg .rax) (.imm 5), 5⟩]

def tagRead : Instr := ⟨.movx .zero .d .b .r12 (.mem (fromReg .rbp)), 5⟩
def tagReduce : Instr := ⟨.lea .d .rcx {base := some .r12, disp := -2#64}, 5⟩
def tagCmp : Instr := ⟨.bin .cmp .d (.reg .rcx) (.imm 1), 3⟩
def tagJump : Instr := ⟨.jcc .a 509#64, 6⟩

def testTag : List Instr := [tagRead,tagReduce,tagCmp,tagJump]

def leave : List Instr := returnCode 200#64 7

private def decodedSlice (i count : Nat) :=
  ((LiftXImage.X86_64.instructions.drop i).take count).mapM decodeChunk

theorem entry_images : decodedSlice 0 7 = some enter ∧ decodedSlice 7 4 = some setup ∧
    decodedSlice 11 4 = some testTag ∧ decodedSlice (LiftXImage.X86_64.instructions.length - 8) 8 = some leave := by
  decide +kernel

structure Setup (s t : Cpu) : Prop where
  input : t.regs.get .rbp = s.regs.get .rdi
  output : t.regs.get .rbx = s.regs.get .rsi
  pool : t.regs.get .r15 = s.rip + 4935#64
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
  {s with regs := s.regs.set .r15 (s.rip + 4929#64), rip := s.rip + 7#64}

private theorem setup_pool (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .r15 {ripRel := true, disp := 4922#64}, 7⟩ s = afterPool s := by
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

structure TagDecision (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.mem.read (s.regs.get .rbp) = 2#8 ∨ s.mem.read (s.regs.get .rbp) = 3#8 then 19#64 else 528#64)
  tag : t.regs.get .r12 = (s.mem.read (s.regs.get .rbp)).setWidth 64
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  pool : t.regs.get .r15 = s.regs.get .r15
  stack : t.regs.get .rsp = s.regs.get .rsp
  code : t.regs.get .rax = s.regs.get .rax
  memory : t.mem = s.mem
  live : t.ms = none

def loadByte (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .r12 ((s.mem.read (s.regs.get .rbp)).setWidth 64), rip := s.rip + 5#64}

theorem byte_step (s : Cpu) (live : s.ms = none) :
    step tagRead s = loadByte s := by
  have mask : ∀ b : BitVec 8, b.setWidth 64 &&& Size.b.mask &&& Size.d.mask = b.setWidth 64 := by
    decide +kernel
  simp [tagRead,loadByte,step,Cpu.stopped,live,Op.lockIllegal,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
    Cpu.setRip,Cpu.setReg,Cpu.getReg,Value.writeView,Value.trunc, Ea.addr,Ea.offset,fromReg,Mem.readSize,
    Mem.readN,Size.bytes,Cpu.readMem,Value.zext,mask]

def reduced (v : Val) := Value.trunc .d (v + (-2#64))

def reduceByte (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rcx (reduced (s.regs.get .r12)), rip := s.rip + 5#64}

theorem reduce_step (s : Cpu) (live : s.ms = none) :
    step tagReduce s = reduceByte s := by
  simp [tagReduce,reduceByte,reduced,step,Cpu.stopped,live,Op.lockIllegal,Cpu.setRip,Cpu.setReg,Cpu.getReg,
    Value.writeView,Value.trunc,Ea.addr,Ea.offset]

def compared (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .d (Value.trunc .d (s.regs.get .rcx)) 1 s.flags, rip := s.rip + 3#64}

theorem compare_step (s : Cpu) (live : s.ms = none) :
    step tagCmp s = compared s := by
  simp [tagCmp,compared,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Cpu.getReg,Cpu.setFlags,Value.trunc,show Size.d.mask = 0xffffffff#64 from rfl]

private theorem flag_eq (b : BitVec 8) (f : Flags) :
    Cc.a.eval (Flags.sub .d (Value.trunc .d (reduced (b.setWidth 64))) 1 f) =
      decide (¬(b = 2#8 ∨ b = 3#8)) := by
  have checked : ∀ x : BitVec 8,
      let v := Value.trunc .d (reduced (x.setWidth 64))
      (!Flags.subCF .d v 1 && !Value.isZero .d (Flags.subResult .d v 1)) =
        decide (¬(x = 2#8 ∨ x = 3#8)) := by decide +kernel
  exact checked b

private theorem four_steps {s a b c d : Cpu}
    (ha : step tagRead s = a) (hb : step tagReduce a = b) (hc : step tagCmp b = c) (hd : step tagJump c = d) :
    execute testTag s = d := by
  simp only [testTag,execute,List.foldl_cons,List.foldl_nil,ha,hb,hc,hd]

private def branched (s : Cpu) : Cpu :=
  {s with rip := if Cc.a.eval s.flags then s.rip + BitVec.ofNat 64 6 + 509#64 else s.rip + BitVec.ofNat 64 6}

private theorem branch_step (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 6#64 + 509#64) = true) :
    step tagJump s = branched s :=
  step_jcc .a 509#64 live (fun _ => target)

private theorem read_live (s : Cpu) (live : s.ms = none) : (loadByte s).ms = none := live
private theorem reduce_live (s : Cpu) (live : s.ms = none) : (reduceByte s).ms = none := by simp only [reduceByte,live]
private theorem compare_live (s : Cpu) (live : s.ms = none) : (compared s).ms = none := by simp only [compared,live]

private theorem rip_mid (s : Cpu) :
    (compared (reduceByte (loadByte s))).rip + 6#64 + 509#64 = s.rip + 528#64 := by
  simp only [compared,reduceByte,loadByte,BitVec.add_assoc,BitVec.reduceAdd]

private theorem after_compare (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 528#64) = true) :
    execute testTag s = branched (compared (reduceByte (loadByte s))) :=
  four_steps (byte_step s live) (reduce_step _ (read_live s live))
    (compare_step _ (reduce_live _ (read_live s live)))
    (branch_step _ (compare_live _ (reduce_live _ (read_live s live)))
      ((congrArg canonical (rip_mid s)).trans target))

private theorem branch_flags (s : Cpu) :
    Cc.a.eval (compared (reduceByte (loadByte s))).flags =
      decide (¬(s.mem.read (s.regs.get .rbp) = 2#8 ∨ s.mem.read (s.regs.get .rbp) = 3#8)) := by
  have a : (loadByte s).regs.get .r12 = (s.mem.read (s.regs.get .rbp)).setWidth 64 := by
    simp [loadByte]
  have b : (reduceByte (loadByte s)).regs.get .rcx = reduced ((loadByte s).regs.get .r12) := by
    simp [reduceByte]
  unfold compared
  dsimp only
  rw [b,a]
  exact flag_eq _ _

theorem tag_decision (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 528#64) = true) :
    TagDecision s (execute testTag s) := by
  rw [after_compare s live target]
  unfold branched
  rw [branch_flags]
  by_cases ok : s.mem.read (s.regs.get .rbp) = 2#8 ∨ s.mem.read (s.regs.get .rbp) = 3#8 <;>
    constructor <;> simp (config := {decide := true}) [ok, compared, reduceByte, loadByte,
      live, BitVec.add_assoc, Regs.get_set_ne, -not_or]

end Crypto.Secp256k1.LiftX.X86_64
