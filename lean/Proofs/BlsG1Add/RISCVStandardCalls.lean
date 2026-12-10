import Proofs.BlsG1Add.RISCVStandardDoubling

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4300000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64 (linkedCall address release)
open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance pc_put pc_advance reg_zero)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (observations DataGrants run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFpNeg (modulus)

def doubleCall : Op := linkedCall Crypto.BlsG1Add.StandardImage.riscvDoubleDelta 376
def selectCall : Op := linkedCall Crypto.BlsG1Add.StandardImage.riscvSelectDelta 386

def enterDoubleCode := doubleArgs ++ [doubleCall]
def enterSelectCode := selectArgs ++ [selectCall]

theorem call_sites :
    checkFragment StandardImage.riscvInstructions 372 (aesOps enterDoubleCode) = true ∧
    checkFragment StandardImage.riscvInstructions 380 (aesOps enterSelectCode) = true ∧
    checkFragment StandardImage.riscvInstructions 416 (aesOps release) = true := by decide +kernel

private def linkedState (s : CPU) (pc : Addr) : CPU := {s with pc}

private theorem linked_reg (s : CPU) (pc : Addr) (r : BitVec 5) : (linkedState s pc).reg r = s.reg r := rfl

private theorem linked_mem (s : CPU) (pc : Addr) : (linkedState s pc).mem = s.mem := rfl

private def doubleRegState (s : CPU) : CPU :=
  ((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 2#5+288#64)).put 1#5 (s.pc+8#64)

private theorem double_reg_memory (s : CPU) : (doubleRegState s).mem = s.mem := rfl

private theorem double_effect (s : CPU) :
    execute enterDoubleCode s =
      linkedState (doubleRegState s) (s.pc+4#64+BitVec.ofInt 64 (Crypto.BlsG1Add.StandardImage.riscvDoubleDelta-376)) := by
  simp [linkedState,doubleRegState,enterDoubleCode,doubleArgs,doubleCall,linkedCall,address,scalar,execute,
    Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,reg_put,reg_advance,pc_put,pc_advance,BitVec.add_assoc, show s.reg 0#5 = 0#64 from reg_zero s]
  rfl

attribute [local irreducible] execute

theorem entered_memory (s : CPU) : (execute enterDoubleCode s).mem = s.mem :=
  (congrArg CPU.mem (double_effect s)).trans ((linked_mem _ _).trans (double_reg_memory s))

theorem enter_double {base : Addr} (c : Invocation base) {s : CPU} (ready : AtWrapper c.cpu s 372)
    (prior : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true)
    (canonical : ∀ i, inputValue (layout c.cpu) s.mem false i < modulus) :
    Path c.cpu s (observations (aesOps enterDoubleCode) s) (execute enterDoubleCode s) ∧
      AtDouble c (execute enterDoubleCode s) := by
  have start := fragment_path ready.placed ready.pc call_sites.1
    (DataGrants.no_memory _ _ (by decide +kernel))
  have effect := double_effect s
  have register (r : BitVec 5) : (execute enterDoubleCode s).reg r =
      (doubleRegState s).reg r :=
    (congrArg (fun t : CPU => t.reg r) effect).trans (linked_reg _ _ r)
  have frame : (execute enterDoubleCode s).mem = s.mem :=
    (congrArg CPU.mem effect).trans ((linked_mem _ _).trans (double_reg_memory s))
  refine ⟨start,⟨?_,?_,?_,?_,?_,?_,?_,?_, start.keeps_placed ready.placed,
    ⟨by intro op; rw [frame]; exact ready.pool.words op,by rw [frame]; exact ready.pool.inverse⟩,
    (fun op => frame.symm ▸ ready.windows op), fun a h => start.keeps_grant a (prior a h),
    fun i => by rw [frame]; exact canonical i⟩⟩
  · rw [effect,ready.pc]
    change c.cpu.pc+372#64+4#64+_ = c.cpu.pc+BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.riscvDoubleDelta
    simp only [BitVec.add_assoc]
    rfl
  · rw [register]
    simpa [doubleRegState,reg_put] using ready.first
  · rw [register]
    simpa [doubleRegState,reg_put] using ready.second
  · rw [register]
    simpa [doubleRegState,reg_put] using ready.output
  · rw [register]
    simpa [doubleRegState,reg_put] using ready.stack
  · rw [register]
    simp [doubleRegState,reg_put]
    exact ready.stack
  · rw [register]
    simpa [doubleRegState,reg_put] using ready.first
  · rw [register]
    simp only [doubleRegState,reg_put,ite_false,ite_true,decide_eq_true_eq]
    rw [ready.pc,BitVec.add_assoc]
    rfl

def selectorEntryCode : List Op := [scalar (.add 13 0 12) 2,scalar (.addi 12 12 576#64) 4]

def selectorBody (s : CPU) := execute selectorEntryCode s

structure SelectorEntry (s t : CPU) : Prop where
  pc : t.pc = s.pc+6#64
  first : t.reg 10#5 = s.reg 10#5
  second : t.reg 11#5 = s.reg 11#5
  work : t.reg 13#5 = s.reg 12#5
  result : t.reg 12#5 = s.reg 12#5+576#64
  stack : t.reg 2#5 = s.reg 2#5
  link : t.reg 1#5 = s.reg 1#5
  output : t.reg 19#5 = s.reg 19#5
  memory : t.mem = s.mem

theorem selector_entry (s : CPU) : SelectorEntry s (selectorBody s) := by
  constructor <;> simp [selectorBody,selectorEntryCode,scalar,execute,Crypto.Poly1305.RISCV64.scalar,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    reg_put,reg_advance,pc_put,pc_advance,BitVec.add_assoc,show s.reg 0#5 = 0#64 from reg_zero s]

theorem selector_entry_site : checkFragment riscvSelectInstructions 0 (aesOps selectorEntryCode) = true := by
  decide +kernel

structure AtSelector {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = Image.selector.addr c.cpu+6#64
  first : s.reg 10#5 = (layout c.cpu).first
  second : s.reg 11#5 = (layout c.cpu).second
  result : s.reg 12#5 = (layout c.cpu).work+576#64
  work : s.reg 13#5 = (layout c.cpu).work
  stack : s.reg 2#5 = (layout c.cpu).work
  link : s.reg 1#5 = c.cpu.pc+390#64
  output : s.reg 19#5 = (layout c.cpu).destination
  placed : Placed c.cpu s

private def selectorRegState (s : CPU) : CPU :=
  (((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 18#5)).put 12#5 (s.reg 2#5)).put 1#5 (s.pc+10#64)

private theorem selector_reg_memory (s : CPU) : (selectorRegState s).mem = s.mem := rfl

theorem select_effect (s : CPU) :
    execute enterSelectCode s =
      linkedState (selectorRegState s) (s.pc+6#64+BitVec.ofInt 64 (Crypto.BlsG1Add.StandardImage.riscvSelectDelta-386)) := by
  simp [linkedState,selectorRegState,enterSelectCode,selectArgs,selectCall,linkedCall,scalar,execute,
    Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,reg_put,reg_advance,pc_put,pc_advance,BitVec.add_assoc, show s.reg 0#5 = 0#64 from reg_zero s]
  rfl

theorem enter_select {base : Addr} (c : Invocation base) {entry s : CPU} (ready : DoubleDone c entry s)
    (placed : Placed c.cpu s) :
    let raw := execute enterSelectCode s
    Path c.cpu s (observations (aesOps enterSelectCode) s ++ observations (aesOps selectorEntryCode) raw)
      (selectorBody raw) ∧ AtSelector c (selectorBody raw) ∧ (selectorBody raw).mem = s.mem := by
  have pc : s.pc = c.cpu.pc+BitVec.ofNat 64 380 := ready.pc
  have start := fragment_path placed pc call_sites.2.1 (DataGrants.no_memory _ _ (by decide +kernel))
  have effect := select_effect s
  have regs (r : BitVec 5) : (execute enterSelectCode s).reg r = (selectorRegState s).reg r :=
    (congrArg (fun t : CPU => t.reg r) effect).trans (linked_reg _ _ r)
  let raw := execute enterSelectCode s
  have rawPC : raw.pc = Image.selector.addr c.cpu := by
    rw [show raw = _ from effect,ready.pc]
    change c.cpu.pc+380#64+6#64+_ = c.cpu.pc+BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.riscvSelectDelta
    simp only [BitVec.add_assoc]
    rfl
  have here : raw.pc = Image.selector.addr c.cpu + BitVec.ofNat 64 0 := by simpa using rawPC
  have head := Path.one (start.keeps_placed placed) Image.selector selector_entry_site here
    (DataGrants.no_memory _ _ (by decide +kernel))
  have stepModel : Crypto.AES128CTR.RISCV64.runDecoded (aesOps selectorEntryCode) raw = selectorBody raw := run_core _ _
  rw [stepModel] at head
  have step := selector_entry raw
  have walked := start.append head
  have work : raw.reg 12#5 = (layout c.cpu).work := by
    rw [regs]
    simpa [selectorRegState,reg_put] using ready.stack
  refine ⟨walked,⟨step.pc.trans (congrArg (·+6#64) rawPC),step.first.trans ?_,step.second.trans ?_,
    step.result.trans (congrArg (·+576#64) work),step.work.trans work,step.stack.trans ?_,step.link.trans ?_,
    step.output.trans ?_,walked.keeps_placed placed⟩,step.memory.trans ?_⟩
  · rw [regs]; simpa [selectorRegState,reg_put] using ready.first
  · rw [regs]; simpa [selectorRegState,reg_put] using ready.second
  · rw [regs]; simpa [selectorRegState,reg_put] using ready.stack
  · rw [regs]
    simp only [selectorRegState,reg_put,ite_false,ite_true,decide_eq_true_eq]
    rw [ready.pc,BitVec.add_assoc]
    rfl
  · rw [regs]; simpa [selectorRegState,reg_put] using ready.output
  · exact (congrArg CPU.mem effect).trans ((linked_mem _ _).trans (selector_reg_memory s))

end Crypto.BlsG1Add.Standard.RISCV64
