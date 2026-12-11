import Proofs.X25519Invert.RISCV64RoundControl
import Proofs.X25519Invert.RISCV64Copy

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.X25519.Mul.Standard.RISCV64 (SerialResult stackBase stackImage)

def retainSquare : List Op := copyPrefix 2#5 2#5 0 32 2 2 4
def skipCopy : Op := scalar (.jump 18#64) 2

theorem retain_checked : checkFragment .invert 0x64 retainSquare = true := by decide +kernel
theorem skip_copy_checked : checkFragment .invert 0x62 [skipCopy] = true := by decide +kernel

theorem retain_separation (s : CPU) (i : Nat) (hi : i < 4) (j : Fin 8) :
    8 * 4 ≤ ((s.reg 2#5 + BitVec.ofNat 64 (0 + 8 * i) + BitVec.ofNat 64 j.val) -
      (s.reg 2#5 + BitVec.ofNat 64 32)).toNat := by
  have cancel : s.reg 2#5 + BitVec.ofNat 64 (0 + 8 * i) + BitVec.ofNat 64 j.val -
      (s.reg 2#5 + BitVec.ofNat 64 32) = BitVec.ofNat 64 (8 * i + j.val) - 32#64 := by
    simp only [Nat.zero_add, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
    rw [show s.reg 2#5 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val + (-(s.reg 2#5) + -32#64) =
        (s.reg 2#5 + -(s.reg 2#5)) + (BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val + -32#64) by ac_rfl]
    simp [BitVec.add_neg_eq_sub]
  rw [cancel, BitVec.toNat_sub]
  change 8 * 4 ≤ (2^64 - 32 + ((8 * i + j.val) % 2^64)) % 2^64
  have h := j.isLt
  rw [Nat.mod_eq_of_lt (by omega : 8 * i + j.val < 2^64)]
  rw [Nat.mod_eq_of_lt (by omega : 2^64 - 32 + (8 * i + j.val) < 2^64)]
  omega

theorem retain_effect (s : CPU) : CopyResult s (execute retainSquare s) 2#5 2#5 0 32 4 :=
  copy_prefix s 2#5 2#5 0 32 2 2 4 (by decide) (by decide) (retain_separation s)

private theorem grant_read_part {m : Arm64.Memory} {p : Addr} {i : Nat} (hi : i + 8 ≤ 32)
    (grant : m.canRead p 32 = true) : m.canRead (p + BitVec.ofNat 64 i) 8 = true := by
  have byte {m : Arm64.Memory} {p : Addr} {length : Nat} (h : m.canRead p length = true)
      (j : Nat) (hj : j < length) : m.canRead (p + BitVec.ofNat 64 j) 1 = true := by
    induction j generalizing p length with
    | zero =>
      cases length with
      | zero => omega
      | succ n =>
        simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          Bool.and_eq_true] at h
        simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Arm64.Memory.canRead, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Bool.and_true, Bool.and_eq_true]
        exact ⟨h.1.1, h.2.1⟩
    | succ j ih =>
      cases length with
      | zero => omega
      | succ n =>
        have hTail : m.canRead (p + 1#64) n = true := by
          simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Bool.and_eq_true] at h
          simpa only [Arm64.Memory.canRead, Bool.and_eq_true] using And.intro h.1.2 h.2.2
        have facts := ih hTail (by omega)
        simpa only [Nat.succ_eq_add_one, Nat.add_comm j 1, BitVec.ofNat_add, BitVec.add_assoc] using facts
  apply Crypto.ARM64.Imported.caller_read_of_bytes
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact byte grant _ (by omega)

private theorem grant_write_part {m : Arm64.Memory} {p : Addr} {i : Nat} (hi : i + 8 ≤ 32)
    (grant : m.canWrite p 32 = true) : m.canWrite (p + BitVec.ofNat 64 i) 8 = true := by
  unfold Arm64.Memory.canWrite at grant ⊢
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp grant _ (by omega)

private theorem retain_grants (s : CPU) (g : StackGrants s) : DataGrants retainSquare s := by
  have aligned (n i : Nat) (fits : n % 8 = 0) :
      (s.reg 2#5 + BitVec.ofNat 64 (n + 8 * i)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have baseAlignment := g.aligned
    omega
  apply copy_grants s 2#5 2#5 0 32 2 2 4 (by decide) (by decide)
    (fun i _ => aligned 0 i (by decide)) (fun i _ => aligned 32 i (by decide)) _ _
    (retain_separation s)
  · intro i hi
    exact grant_read_part (by omega) g.squareRead
  · intro i hi
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact grant_write_part (by omega) g.accumWrite

def afterSquare (s : CPU) := afterTable (CallSite.square.product s)
def afterProducts (s : CPU) (i : Fin 255) : CPU :=
  if exponent.testBit i.val then skipCopy.step (CallSite.multiply.product (afterSquare s))
  else execute retainSquare (afterSquare s)

def runRound (s : CPU) (i : Fin 255) := execute latchCode (afterProducts s i)

private theorem StackGrants.transport {s out : CPU} (before : StackGrants s) (sp : out.reg 2#5 = s.reg 2#5)
    (src : out.reg 19#5 = s.reg 19#5) (mem : out.mem = s.mem) : StackGrants out := by
  cases before
  constructor <;> simp only [sp, src, mem] <;> assumption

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
  have src := site.product_keeps s 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)
  constructor <;> simp only [sp, src]
  · exact before.aligned
  · exact read _ _ before.squareRead
  · exact write _ _ before.squareWrite
  · exact before.inputAligned
  · exact read _ _ before.inputRead
  · exact read _ _ before.accumRead
  · exact write _ _ before.accumWrite
  · exact read _ _ before.scratchRead
  · exact write _ _ before.scratchWrite

private theorem retain_keeps_grants (s : CPU) (g : StackGrants s) : StackGrants (execute retainSquare s) := by
  have effect := retain_effect s
  have sp := effect.regs 2#5 (by decide)
  have src := effect.regs 19#5 (by decide)
  have read (p : Addr) (n : Nat) (granted : s.mem.canRead p n = true) :
      (execute retainSquare s).mem.canRead p n = true := by
    rw [effect.memory]
    exact writeWords_canRead _ _ _ _ _ _ granted
  have write (p : Addr) (n : Nat) (granted : s.mem.canWrite p n = true) :
      (execute retainSquare s).mem.canWrite p n = true := by
    rwa [effect.memory, writeWords_canWrite]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [sp, src]
  · exact g.aligned
  · exact read _ _ g.squareRead
  · exact write _ _ g.squareWrite
  · exact g.inputAligned
  · exact read _ _ g.inputRead
  · exact read _ _ g.accumRead
  · exact write _ _ g.accumWrite
  · exact read _ _ g.scratchRead
  · exact write _ _ g.scratchWrite

private theorem code_position (base disp : Addr) (s : CPU) (pc : s.pc = base + disp) :
    s.pc = Routine.invert.address base + disp := by
  simpa only [Routine.address, Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pc

private theorem table_alignment (base : Addr) (aligned : base.toNat % 8 = 0) (n : Nat) (fits : n < 4) :
    (tableBase base + BitVec.ofNat 64 (8 * n)).toNat % 8 = 0 := by
  rw [tableBase, BitVec.add_assoc, BitVec.toNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  change (base.toNat + (1496 + 8 * n) % 2^64) % 2^64 % 8 = 0
  rw [Nat.mod_eq_of_lt (by omega : 1496 + 8 * n < 2^64)]
  omega

def OutsideBody (sp p : Addr) : Prop := 64 ≤ (p - (sp - 64#64)).toNat ∧ 32 ≤ (p - sp).toNat ∧ 32 ≤ (p - (sp + 32#64)).toNat

structure BodyFrame (s out : CPU) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  destination : out.reg 9#5 = s.reg 9#5
  outside : ∀ p, OutsideBody (s.reg 2#5) p → out.mem.cells p = s.mem.cells p

theorem BodyFrame.trans {s t out : CPU} (first : BodyFrame s t) (second : BodyFrame t out) : BodyFrame s out :=
  ⟨second.stack.trans first.stack, second.destination.trans first.destination,
    fun p h => (second.outside p (first.stack.symm ▸ h)).trans (first.outside p h)⟩

theorem CallSite.frame (site : CallSite) (s : CPU)
    (effect : SerialResult (site.callee s) (site.product s)) : BodyFrame s (site.product s) := by
  obtain ⟨_, _, _, dest, mem, stable⟩ := site.prepare_effect s
  have input : (site.callee s).mem = s.mem := by
    change (site.enter (site.prepare s)).mem = _
    rw [site.effect]
    exact mem
  have address : (site.callee s).reg 12#5 = s.reg 2#5 + site.destOffset := (site.enter_keeps _ _ (by decide)).trans dest
  have sp : (site.callee s).reg 2#5 = s.reg 2#5 :=
    (site.enter_keeps _ _ (by decide)).trans (stable _ (by decide) (by decide) (by decide))
  refine ⟨effect.stack.trans sp, site.product_keeps s 9#5 (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro p outside
  have safe : 32 ≤ (p - (s.reg 2#5 + site.destOffset)).toNat := by
    cases site
    · simpa only [CallSite.destOffset, BitVec.add_zero] using outside.2.1
    · exact outside.2.2
  rw [effect.memory, address, writeWords_outside _ _ _ _ _ safe, stackImage]
  have scratch : stackBase (site.callee s) = s.reg 2#5 - 64#64 := by
    change (site.callee s).reg 2#5 - 64#64 = _
    rw [sp]
  rw [scratch, writeWords_outside _ _ _ _ _ outside.1, input]

def afterSquareEvents (s : CPU) : List (List Access) :=
  CallSite.square.events s ++ observations tableCode (CallSite.square.product s)

def afterProductsEvents (s : CPU) (i : Fin 255) : List (List Access) :=
  afterSquareEvents s ++ if exponent.testBit i.val then CallSite.multiply.events (afterSquare s) ++
    observations [skipCopy] (CallSite.multiply.product (afterSquare s))
  else observations retainSquare (afterSquare s)

def roundEvents (s : CPU) (i : Fin 255) : List (List Access) :=
  afterProductsEvents s i ++ observations latchCode (afterProducts s i)

structure RoundExit (base : Addr) (s : CPU) (i : Fin 255) : Prop where
  path : LinkedReplay base s (roundEvents s i) (runRound s i)
  pc : (runRound s i).pc = (if 0 < i.val then base + 0x2e#64 else base + 0x7a#64)
  index : (runRound s i).reg 18#5 = BitVec.ofNat 64 i.val - 1#64
  grants : StackGrants (runRound s i)
  tableValue : (CallSite.square.product s).mem.read64 (tableAddress (CallSite.square.product s) i.val) = exponentWord (i.val / 64)
  squarePC : (CallSite.square.product s).pc = base + 0x38#64
  squareIndex : (CallSite.square.product s).reg 18#5 = BitVec.ofNat 64 i.val
  tablePath : LinkedReplay base s (afterSquareEvents s) (afterSquare s)
  tablePC : (afterSquare s).pc = (if exponent.testBit i.val then base + 0x58#64 else base + 0x64#64)
  tableGrants : StackGrants (afterSquare s)
  tableStack : (afterSquare s).reg 2#5 = s.reg 2#5
  latchPC : (afterProducts s i).pc = base + 0x74#64
  latchIndex : (afterProducts s i).reg 18#5 = BitVec.ofNat 64 i.val
  frame : BodyFrame s (runRound s i)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 650000 in
theorem round_replay {base : Addr} (s : CPU) (i : Fin 255)
    (pc : s.pc = base + 0x2e#64) (index : s.reg 18#5 = BitVec.ofNat 64 i.val)
    (code : LinkedCodeLoaded base s.mem) (rights : CodeRights base s)
    (table : TableLoaded base s.mem) (aligned : base.toNat % 8 = 0) (grants : StackGrants s) : RoundExit base s i := by
  let square := CallSite.square.product s
  obtain ⟨squarePath, squarePC, serial, _⟩ := CallSite.square.execute_product pc code rights grants
  have squareIndex : square.reg 18#5 = BitVec.ofNat 64 i.val :=
    (CallSite.square.product_keeps s _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans index
  have squareSP := CallSite.square.keeps_grants s grants serial
  have start : square.pc = base + 0x38#64 := by rw [show square.pc = _ from squarePC, BitVec.add_assoc]; rfl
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
  have stable : StackGrants (afterSquare s) := squareSP.transport (regs _ (by decide) (by decide)) (regs _ (by decide) (by decide)) memory
  have tableFrame : BodyFrame square (afterSquare s) := ⟨regs _ (by decide) (by decide),
    regs _ (by decide) (by decide), fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) memory⟩
  have frontFrame := (CallSite.square.frame s serial).trans tableFrame
  have branch : (afterSquare s).pc = (if exponent.testBit i.val then base + 0x58#64 else base + 0x64#64) := by
    change (afterTable square).pc = _
    rw [jump, start]
    split <;> simp only [BitVec.add_assoc] <;> rfl
  have products : LinkedReplay base s (afterProductsEvents s i) (afterProducts s i) ∧
      (afterProducts s i).pc = base + 0x74#64 ∧
      (afterProducts s i).reg 18#5 = BitVec.ofNat 64 i.val ∧ StackGrants (afterProducts s i) ∧
      BodyFrame s (afterProducts s i) := by
    have counter : (afterSquare s).reg 18#5 = BitVec.ofNat 64 i.val := (regs _ (by decide) (by decide)).trans squareIndex
    cases bit : exponent.testBit i.val with
    | false =>
      let ready := afterSquare s
      have atCopy : ready.pc = base + 0x64#64 := by simpa [bit] using branch
      have copy := fragment_replay retain_checked (code_position base _ _ atCopy)
        (head.keeps_code code) ((head.keeps_code_rights rights).permits .invert) (retain_grants _ stable)
      have effect := retain_effect ready
      have finish : (execute retainSquare ready).pc = base + 0x74#64 := by
        change ready.pc + 2#64 + 2#64 + 2#64 + 2#64 + 2#64 + 2#64 + 2#64 + 2#64 = _
        rw [atCopy]
        simp only [BitVec.add_assoc]
        rfl
      have keep := retain_keeps_grants ready stable
      have frame : BodyFrame ready (execute retainSquare ready) :=
        ⟨effect.regs 2#5 (by decide), effect.regs 9#5 (by decide), by
          intro p held
          rw [effect.memory]
          exact writeWords_outside _ _ _ _ _ held.2.2⟩
      exact ⟨by simpa only [afterProducts, afterProductsEvents, bit, Bool.false_eq_true, if_false] using head.append copy,
        by simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using finish,
        by simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using (effect.regs 18#5 (by decide)).trans counter,
        by simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using keep,
        by simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using frontFrame.trans frame⟩
    | true =>
      have nextPc : (afterSquare s).pc = base + 0x58#64 := by simpa [bit] using branch
      obtain ⟨next, back, result, _⟩ :=
        CallSite.multiply.execute_product nextPc (head.keeps_code code) (head.keeps_code_rights rights) stable
      let worked := CallSite.multiply.product (afterSquare s)
      have backPC : worked.pc = base + 0x62#64 := by
        rw [show worked.pc = _ from back, BitVec.add_assoc]
        rfl
      have untilJump := head.append next
      have jump := fragment_replay skip_copy_checked (code_position base _ _ backPC)
        (untilJump.keeps_code code) ((untilJump.keeps_code_rights rights).permits .invert) ⟨rfl, trivial⟩
      have finish : (skipCopy.step worked).pc = base + 0x74#64 := by
        change worked.pc + 18#64 = _
        rw [backPC, BitVec.add_assoc]
        rfl
      have mulKeep := CallSite.multiply.keeps_grants _ stable result
      have keep : StackGrants (skipCopy.step worked) := mulKeep.transport rfl rfl rfl
      have count := (CallSite.multiply.product_keeps (afterSquare s) 18#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans counter
      have jumpFrame : BodyFrame worked (skipCopy.step worked) := ⟨rfl, rfl, fun _ _ => rfl⟩
      have framed := frontFrame.trans ((CallSite.multiply.frame _ result).trans jumpFrame)
      exact ⟨by simpa only [afterProducts, afterProductsEvents, bit, if_true, List.append_assoc] using untilJump.append jump,
        by simpa only [afterProducts, bit, if_true] using finish,
        by simpa only [afterProducts, bit, if_true] using count,
        by simpa only [afterProducts, bit, if_true] using keep,
        by simpa only [afterProducts, bit, if_true] using framed⟩
  obtain ⟨top, latchPC, latchIndex, latchStack, latchFrame⟩ := products
  let state := afterProducts s i
  have tail := fragment_replay fragments_checked.2 (code_position base _ state latchPC)
    (top.keeps_code code) ((top.keeps_code_rights rights).permits .invert) ⟨rfl, rfl, trivial⟩
  obtain ⟨jumpBack, nextIndex, lastMem⟩ := latch_effect state i latchIndex
  refine ⟨top.append tail, ?_, nextIndex.trans (congrArg (· - 1#64) latchIndex),
    latchStack.transport (latch_keeps state 2#5 (by decide)) (latch_keeps state 19#5 (by decide)) lastMem, word, start, squareIndex, head, branch, stable, frontFrame.stack, latchPC, latchIndex,
    latchFrame.trans ⟨latch_keeps state 2#5 (by decide), latch_keeps state 9#5 (by decide),
      fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) lastMem⟩⟩
  change (execute latchCode state).pc = _
  rw [show (execute latchCode state).pc = _ from jumpBack, show state.pc = _ from latchPC]
  split <;> simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl

end Crypto.X25519.Invert.RISCV64
