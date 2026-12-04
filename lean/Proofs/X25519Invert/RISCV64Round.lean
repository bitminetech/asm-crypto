import Proofs.X25519Invert.RISCV64RoundControl

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.X25519.Mul.RISCV64 (SerialResult stackBase stackImage)

def afterSquare (s : CPU) := afterTable (CallSite.square.product s)
def afterProducts (s : CPU) (i : Fin 255) : CPU :=
  if exponent.testBit i.val then CallSite.multiply.product (afterSquare s) else afterSquare s

def runRound (s : CPU) (i : Fin 255) := execute latchCode (afterProducts s i)

private theorem StackGrants.transport {s out : CPU} (before : StackGrants s) (sp : out.reg 2#5 = s.reg 2#5)
    (mem : out.mem = s.mem) : StackGrants out := by
  constructor
  · rw [sp]; exact before.aligned
  · rw [sp, mem]; exact before.inputRead
  · rw [sp, mem]; exact before.accumRead
  · rw [sp, mem]; exact before.accumWrite
  · rw [sp, mem]; exact before.scratchRead
  · rw [sp, mem]; exact before.scratchWrite

theorem CallSite.keeps_grants (site : CallSite) (s : CPU) (before : StackGrants s)
    (result : SerialResult (site.callee s) (site.product s)) : StackGrants (site.product s) := by
  have sp := site.product_keeps s 2#5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have read (p : Addr) (n : Nat) (granted : s.mem.canRead p n = true) : (site.product s).mem.canRead p n = true := by
    rw [result.memory, stackImage]
    refine writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ ?_)
    have input : (site.callee s).mem = s.mem := by
      change (site.enter (site.prepare s)).mem = _
      rw [site.effect]
      exact (site.prepare_effect s).2.2.2.2.1
    rwa [input]
  have write (p : Addr) (n : Nat) (granted : s.mem.canWrite p n = true) : (site.product s).mem.canWrite p n = true := by
    rw [result.memory, stackImage, writeWords_canWrite, writeWords_canWrite]
    have input : (site.callee s).mem = s.mem := by
      change (site.enter (site.prepare s)).mem = _
      rw [site.effect]
      exact (site.prepare_effect s).2.2.2.2.1
    rwa [input]
  constructor <;> rw [sp]
  · exact before.aligned
  · exact read _ _ before.inputRead
  · exact read _ _ before.accumRead
  · exact write _ _ before.accumWrite
  · exact read _ _ before.scratchRead
  · exact write _ _ before.scratchWrite

private theorem code_position (base disp : Addr) (s : CPU) (pc : s.pc = base + disp) :
    s.pc = Routine.invert.address base + disp := by
  simpa only [Routine.address, Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pc

private theorem table_alignment (base : Addr) (aligned : base.toNat % 8 = 0) (n : Nat) (fits : n < 4) :
    (tableBase base + BitVec.ofNat 64 (8 * n)).toNat % 8 = 0 := by
  rw [tableBase, BitVec.add_assoc, BitVec.toNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  change (base.toNat + (1512 + 8 * n) % 2^64) % 2^64 % 8 = 0
  rw [Nat.mod_eq_of_lt (by omega : 1512 + 8 * n < 2^64)]
  omega

def OutsideBody (sp p : Addr) : Prop := 64 ≤ (p - (sp - 64#64)).toNat ∧ 32 ≤ (p - (sp + 32#64)).toNat

structure BodyFrame (s out : CPU) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  destination : out.reg 9#5 = s.reg 9#5
  outside : ∀ p, OutsideBody (s.reg 2#5) p → out.mem.cells p = s.mem.cells p

theorem BodyFrame.trans {s t out : CPU} (first : BodyFrame s t) (second : BodyFrame t out) : BodyFrame s out :=
  ⟨second.stack.trans first.stack, second.destination.trans first.destination,
    fun p h => (second.outside p (first.stack.symm ▸ h)).trans (first.outside p h)⟩

private theorem CallSite.frame (site : CallSite) (s : CPU)
    (effect : SerialResult (site.callee s) (site.product s)) : BodyFrame s (site.product s) := by
  obtain ⟨_, dest, _, _, mem, stable⟩ := site.prepare_effect s
  have input : (site.callee s).mem = s.mem := by
    change (site.enter (site.prepare s)).mem = _
    rw [site.effect]
    exact mem
  have address : (site.callee s).reg 10#5 = s.reg 2#5 + 32#64 := (site.enter_keeps _ _ (by decide)).trans dest
  have sp : (site.callee s).reg 2#5 = s.reg 2#5 :=
    (site.enter_keeps _ _ (by decide)).trans (stable _ (by decide) (by decide) (by decide))
  refine ⟨effect.stack.trans sp, site.product_keeps s 9#5 (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro p outside
  rw [effect.memory, address, writeWords_outside _ _ _ _ _ outside.2, stackImage]
  have scratch : stackBase (site.callee s) = s.reg 2#5 - 64#64 := by
    change (site.callee s).reg 2#5 - 64#64 = _
    rw [sp]
  rw [scratch, writeWords_outside _ _ _ _ _ outside.1, input]

def afterSquareEvents (s : CPU) : List (List Access) :=
  CallSite.square.events s ++ observations tableCode (CallSite.square.product s)

def afterProductsEvents (s : CPU) (i : Fin 255) : List (List Access) :=
  afterSquareEvents s ++ if exponent.testBit i.val then CallSite.multiply.events (afterSquare s) else []

def roundEvents (s : CPU) (i : Fin 255) : List (List Access) :=
  afterProductsEvents s i ++ observations latchCode (afterProducts s i)

structure RoundExit (base : Addr) (s : CPU) (i : Fin 255) : Prop where
  path : LinkedReplay base s (roundEvents s i) (runRound s i)
  pc : (runRound s i).pc = (if 0 < i.val then base + 0x44#64 else base + 0x7e#64)
  index : (runRound s i).reg 18#5 = BitVec.ofNat 64 i.val - 1#64
  grants : StackGrants (runRound s i)
  tableValue : (CallSite.square.product s).mem.read64 (tableAddress (CallSite.square.product s) i.val) = exponentWord (i.val / 64)
  squarePC : (CallSite.square.product s).pc = base + 0x4e#64
  squareIndex : (CallSite.square.product s).reg 18#5 = BitVec.ofNat 64 i.val
  tablePath : LinkedReplay base s (afterSquareEvents s) (afterSquare s)
  tablePC : (afterSquare s).pc = (if exponent.testBit i.val then base + 0x6e#64 else base + 0x78#64)
  tableGrants : StackGrants (afterSquare s)
  tableStack : (afterSquare s).reg 2#5 = s.reg 2#5
  latchPC : (afterProducts s i).pc = base + 0x78#64
  latchIndex : (afterProducts s i).reg 18#5 = BitVec.ofNat 64 i.val
  frame : BodyFrame s (runRound s i)

set_option maxRecDepth 8192 in
theorem round_replay {base : Addr} (s : CPU) (i : Fin 255)
    (pc : s.pc = base + 0x44#64) (index : s.reg 18#5 = BitVec.ofNat 64 i.val)
    (code : LinkedCodeLoaded base s.mem) (rights : CodeRights base s)
    (table : TableLoaded base s.mem) (aligned : base.toNat % 8 = 0) (grants : StackGrants s) : RoundExit base s i := by
  let square := CallSite.square.product s
  obtain ⟨squarePath, squarePC, serial, _⟩ := CallSite.square.execute_product pc code rights grants
  have squareIndex : square.reg 18#5 = BitVec.ofNat 64 i.val :=
    (CallSite.square.product_keeps s _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans index
  have squareSP := CallSite.square.keeps_grants s grants serial
  have start : square.pc = base + 0x4e#64 := by rw [show square.pc = _ from squarePC, BitVec.add_assoc]; rfl
  obtain ⟨read, word⟩ := (squarePath.keeps_table table).limb (i.val / 64) (by have := i.isLt; omega)
  have address : tableAddress square i.val = tableBase base + BitVec.ofNat 64 (8 * (i.val / 64)) := by
    rw [tableAddress, start, tableBase, BitVec.add_assoc base]
    rfl
  rw [← address] at read word
  have tableData := table_data square i squareIndex read (address.symm ▸ table_alignment base aligned _ (by have := i.isLt; omega))
  have halfway := fragment_replay fragments_checked.1 (code_position base _ square start)
    (squarePath.keeps_code code) ((squarePath.keeps_code_rights rights).permits .invert) tableData
  have head := squarePath.append halfway
  obtain ⟨jump, memory, regs⟩ := table_effect square i squareIndex word
  have stable : StackGrants (afterSquare s) := squareSP.transport (regs _ (by decide) (by decide)) memory
  have tableFrame : BodyFrame square (afterSquare s) := ⟨regs _ (by decide) (by decide),
    regs _ (by decide) (by decide), fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) memory⟩
  have frontFrame := (CallSite.square.frame s serial).trans tableFrame
  have branch : (afterSquare s).pc = (if exponent.testBit i.val then base + 0x6e#64 else base + 0x78#64) := by
    change (afterTable square).pc = _
    rw [jump, start]
    split <;> simp only [BitVec.add_assoc] <;> rfl
  have products : LinkedReplay base s (afterProductsEvents s i) (afterProducts s i) ∧
      (afterProducts s i).pc = base + 0x78#64 ∧
      (afterProducts s i).reg 18#5 = BitVec.ofNat 64 i.val ∧ StackGrants (afterProducts s i) ∧
      BodyFrame s (afterProducts s i) := by
    have counter : (afterSquare s).reg 18#5 = BitVec.ofNat 64 i.val := (regs _ (by decide) (by decide)).trans squareIndex
    cases bit : exponent.testBit i.val with
    | false => exact ⟨by simpa only [afterProducts, afterProductsEvents, afterSquareEvents, bit, Bool.false_eq_true, if_false, List.append_nil] using head, by simpa [afterProducts, bit] using branch,
        by simpa [afterProducts, bit] using counter, by simpa [afterProducts, bit] using stable,
        by simpa [afterProducts, bit] using frontFrame⟩
    | true =>
      have nextPc : (afterSquare s).pc = base + 0x6e#64 := by simpa [bit] using branch
      obtain ⟨next, back, result, _⟩ :=
        CallSite.multiply.execute_product nextPc (head.keeps_code code) (head.keeps_code_rights rights) stable
      have backPC : (CallSite.multiply.product (afterSquare s)).pc = base + 0x78#64 := by
        rw [show (CallSite.multiply.product (afterSquare s)).pc = _ from back, BitVec.add_assoc]
        rfl
      have keep := CallSite.multiply.keeps_grants _ stable result
      have count := (CallSite.multiply.product_keeps (afterSquare s) 18#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans counter
      exact ⟨by simpa only [afterProducts, afterProductsEvents, afterSquareEvents, bit, if_true] using head.append next, by simpa [afterProducts, bit] using backPC,
        by simpa [afterProducts, bit] using count, by simpa [afterProducts, bit] using keep,
        by simpa [afterProducts, bit] using frontFrame.trans (CallSite.multiply.frame _ result)⟩
  obtain ⟨top, latchPC, latchIndex, latchStack, latchFrame⟩ := products
  let state := afterProducts s i
  have tail := fragment_replay fragments_checked.2 (code_position base _ state latchPC)
    (top.keeps_code code) ((top.keeps_code_rights rights).permits .invert) ⟨rfl, rfl, trivial⟩
  obtain ⟨jumpBack, nextIndex, lastMem⟩ := latch_effect state i latchIndex
  refine ⟨top.append tail, ?_, nextIndex.trans (congrArg (· - 1#64) latchIndex),
    latchStack.transport (latch_keeps state 2#5 (by decide)) lastMem, word, start, squareIndex, head, branch, stable, frontFrame.stack, latchPC, latchIndex,
    latchFrame.trans ⟨latch_keeps state 2#5 (by decide), latch_keeps state 9#5 (by decide),
      fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) lastMem⟩⟩
  change (execute latchCode state).pc = _
  rw [show (execute latchCode state).pc = _ from jumpBack, show state.pc = _ from latchPC]
  split <;> simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl

end Crypto.X25519.Invert.RISCV64
