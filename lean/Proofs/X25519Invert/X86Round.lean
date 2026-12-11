import Proofs.X25519Invert.X86RoundFrame
import Proofs.X25519Invert.X86Copy

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted loaded)
open Crypto.X25519.Mul.Standard.X86_64 (SerialResult publicEvents linear_address)

structure CodeState (base : Val) (s : Cpu) : Prop where
  caller : loaded instructions base s
  callee : loaded mulInstructions (base + BitVec.ofNat 64 multiplyOffset) s
  table : TableLoaded base s.mem

structure TableRights (base : Val) (a : Authority) : Prop where
  canonicalAddress : ∀ j < 32, canonical (exponentAddress base + BitVec.ofNat 64 j) = true
  readable : ∀ j < 32, a.readable (exponentAddress base + BitVec.ofNat 64 j)
  readOnly : ∀ j < 32, ¬a.writable (exponentAddress base + BitVec.ofNat 64 j)

theorem TableRights.limb {a : Authority} {base : Val} (table : TableRights base a) (n : Nat) (fits : n < 4) :
    DataPermitted a ⟨false, exponentAddress base + BitVec.ofNat 64 (8 * n), 8⟩ := by
  intro p selected
  obtain ⟨j, inside, rfl⟩ := selected
  change j < 8 at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨table.canonicalAddress _ (by omega), table.readable _ (by omega)⟩

theorem LinkedReplay.keeps_images {base : Val} {a : Authority} {s t : Cpu} {ev : List Event}
    (path : LinkedReplay base a s ev t) (code : CodeState base s) (rights : CodeRights base a) (table : TableRights base a) :
    CodeState base t :=
  ⟨path.keeps_code rights.caller code.caller, path.keeps_code rights.multiply code.callee,
    path.keeps_table code.table table.readOnly⟩

private theorem canonical_pc {base : Val} {a : Authority} (rights : CodeRights base a) (n : Nat) (within : n < 221) :
    canonical (base + BitVec.ofNat 64 n) = true :=
  (rights.caller.code _ (by change n < Crypto.Keccak256.byteLength instructions; exact within)).1

def retainSquare : List Instr :=
  copyPrefix .rsp .rsp 0 32 (fun i => if i = 0 then 4 else 5) (fun _ => 5) 4

def skipCopy : Instr := ⟨.jmp (.rel 39#64), 2⟩

theorem retain_checked : checkFragment 0x7e retainSquare = true := by decide +kernel

theorem skip_copy_checked : checkFragment 0x7c [skipCopy] = true := by decide +kernel

theorem retain_separation (s : Cpu) (i : Nat) (hi : i < 4) (j : Fin 8) :
    8 * 4 ≤ ((s.regs.get .rsp + BitVec.ofNat 64 (0 + 8 * i) + BitVec.ofNat 64 j.val) -
      (s.regs.get .rsp + BitVec.ofNat 64 32)).toNat := by
  have cancel : s.regs.get .rsp + BitVec.ofNat 64 (0 + 8 * i) + BitVec.ofNat 64 j.val -
      (s.regs.get .rsp + BitVec.ofNat 64 32) =
      BitVec.ofNat 64 (8 * i + j.val) - 32#64 := by
    simp only [Nat.zero_add, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.neg_add]
    rw [show s.regs.get .rsp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val +
        (-(s.regs.get .rsp) + -32#64) =
        (s.regs.get .rsp + -(s.regs.get .rsp)) +
          (BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val + -32#64) by ac_rfl]
    simp [BitVec.add_neg_eq_sub]
  rw [cancel, BitVec.toNat_sub]
  change 8 * 4 ≤ (2^64 - 32 + ((8 * i + j.val) % 2^64)) % 2^64
  have h := j.isLt
  rw [Nat.mod_eq_of_lt (by omega : 8 * i + j.val < 2^64)]
  change 8 * 4 ≤ (2^64 - 32 + (8 * i + j.val)) % 2^64
  rw [Nat.mod_eq_of_lt (by omega : 2^64 - 32 + (8 * i + j.val) < 2^64)]
  omega

theorem retain_effect (s : Cpu) (live : s.ms = none) :
    CopyResult s (execute retainSquare s) .rsp .rsp 0 32 4 :=
  copy_prefix s .rsp .rsp 0 32 _ _ 4 live (by decide) (by decide) (retain_separation s)

theorem retain_grants {a : Authority} {s : Cpu} (live : s.ms = none) (g : StackGrants a s) :
    DataGrants a retainSquare s := by
  apply copy_grants a s .rsp .rsp 0 32 _ _ 4 live (by decide) (by decide)
  · intro i hi
    simpa [Nat.mul_comm] using g.squareRead ⟨i, hi⟩
  · intro i hi
    simpa [BitVec.ofNat_add, ← BitVec.add_assoc, Nat.mul_comm] using g.accumWrite ⟨i, hi⟩

def afterSquare (s : Cpu) := execute tableCode (CallSite.square.product s)
def afterProducts (s : Cpu) (i : Fin 255) : Cpu :=
  if exponent.testBit i.val then step skipCopy (CallSite.multiply.product (afterSquare s))
  else execute retainSquare (afterSquare s)

def runRound (s : Cpu) (i : Fin 255) := execute latchCode (afterProducts s i)

def afterSquareEvents (s : Cpu) : List Event :=
  CallSite.square.events s ++ publicEvents tableCode (CallSite.square.product s)

def afterProductsEvents (s : Cpu) (i : Fin 255) : List Event :=
  afterSquareEvents s ++ if exponent.testBit i.val then CallSite.multiply.events (afterSquare s) ++
    publicEvents [skipCopy] (CallSite.multiply.product (afterSquare s))
  else publicEvents retainSquare (afterSquare s)

def roundEvents (s : Cpu) (i : Fin 255) : List Event :=
  afterProductsEvents s i ++ publicEvents latchCode (afterProducts s i)

structure RoundExit (base : Val) (a : Authority) (s : Cpu) (i : Fin 255) : Prop where
  path : LinkedReplay base a s (roundEvents s i) (runRound s i)
  pc : (runRound s i).rip = (if 0 < i.val then base + 0x3e#64 else base + 0xab#64)
  index : (runRound s i).regs.get .r12 = BitVec.ofNat 64 i.val - 1#64
  stack : (runRound s i).regs.get .rsp = s.regs.get .rsp
  destination : (runRound s i).regs.get .rbx = s.regs.get .rbx
  source : (runRound s i).regs.get .r13 = s.regs.get .r13
  live : (runRound s i).ms = none
  squarePC : (CallSite.square.product s).rip = base + 0x50#64
  squareSource : (CallSite.square.product s).regs.get .r13 = s.regs.get .r13
  squareIndex : (CallSite.square.product s).regs.get .r12 = BitVec.ofNat 64 i.val
  tablePath : LinkedReplay base a s (afterSquareEvents s) (afterSquare s)
  tablePC : (afterSquare s).rip = (if exponent.testBit i.val then base + 0x6c#64 else base + 0x7e#64)
  tableLive : (afterSquare s).ms = none
  latchPC : (afterProducts s i).rip = base + 0xa5#64
  latchLive : (afterProducts s i).ms = none
  squareArgs : CalleeArgs .square s
  squareSerial : SerialResult (CallSite.square.callee s) (CallSite.square.product s)
  optionalProduct : exponent.testBit i.val = true → CalleeArgs .multiply (afterSquare s) ∧
    SerialResult (CallSite.multiply.callee (afterSquare s)) (CallSite.multiply.product (afterSquare s)) ∧
    (CallSite.multiply.product (afterSquare s)).regs.get .r13 = (afterSquare s).regs.get .r13
  tableSource : (afterSquare s).regs.get .r13 = s.regs.get .r13
  tableStack : (afterSquare s).regs.get .rsp = (CallSite.square.product s).regs.get .rsp
  tableMemory : (afterSquare s).mem = (CallSite.square.product s).mem
  latchStack : (runRound s i).regs.get .rsp = (afterProducts s i).regs.get .rsp
  latchStatus : (runRound s i).regs.get .rax = (afterProducts s i).regs.get .rax
  latchMemory : (runRound s i).mem = (afterProducts s i).mem

private theorem product_stack {site : CallSite} {s : Cpu} (args : CalleeArgs site s)
    (effect : Crypto.X25519.Mul.Standard.X86_64.SerialResult (site.callee s) (site.product s)) :
    (site.product s).regs.get .rsp = s.regs.get .rsp := by
  rw [effect.stack, args.stack, BitVec.sub_add_cancel]

private theorem latch_live (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 103#64) = true) :
    (execute latchCode s).ms = none := by
  let next := step decrement s
  have dec := decrement_effect s live
  have nextLive := (congrArg Cpu.ms dec).trans live
  have pc : next.rip = s.rip + 4#64 := congrArg Cpu.rip dec
  have addr : next.rip + 2#64 + (-109#64) = s.rip - 103#64 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  change (step ⟨.jcc .ge (-109#64), 2⟩ next).ms = none
  rw [step_jcc _ _ nextLive (by intro _; rwa [addr])]
  exact nextLive

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem round_replay {base : Val} {a : Authority} (s : Cpu) (i : Fin 255)
    (pc : s.rip = base + 0x3e#64) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (live : s.ms = none)
    (code : CodeState base s) (rights : CodeRights base a) (tr : TableRights base a) (grants : StackGrants a s) :
    RoundExit base a s i := by
  let square := CallSite.square.product s
  have mulCanonical : canonical (base + BitVec.ofNat 64 multiplyOffset) = true := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using (rights.multiply.code 0 (by decide +kernel)).1
  obtain ⟨sqPath, serial, ret, kept⟩ := CallSite.square.execute_product pc live code.caller code.callee rights grants grants.inputApart
  have squareArgs := CallSite.square.arguments live pc mulCanonical
  have sqSP := product_stack squareArgs serial
  have sqDst : square.regs.get .rbx = s.regs.get .rbx := kept 0
  have sqIndex : square.regs.get .r12 = BitVec.ofNat 64 i.val := (kept (2 : Fin 6)).trans index
  have sqPC : square.rip = base + 0x50#64 := by
    rw [show square.rip = _ from ret, BitVec.add_assoc]
    rfl
  have loaded := sqPath.keeps_images code rights tr
  have pAddress : tableAddress square i.val = exponentAddress base + BitVec.ofNat 64 (8 * (i.val / 64)) := by
    rw [tableAddress, sqPC, exponentAddress, BitVec.add_assoc base]
    rfl
  have mapped := loaded.table.limb (i.val / 64) (by have := i.isLt; omega)
  have read := tr.limb (i.val / 64) (by have := i.isLt; omega)
  rw [← pAddress] at mapped read
  have tableTarget : canonical (square.rip + 46#64) = true := by
    rw [sqPC, BitVec.add_assoc]
    exact canonical_pc rights 126 (by decide)
  obtain ⟨branch, ready, tableMemory⟩ := table_control square i serial.live sqIndex mapped tableTarget
  have table := fragment_replay_observed round_control_decodes.1 sqPC loaded.caller rights.caller
    (table_data square i serial.live sqIndex read) ready
  have front := sqPath.append table
  have tableSP : (afterSquare s).regs.get .rsp = square.regs.get .rsp :=
    table_register square i serial.live sqIndex _ (by decide) (by decide) (by decide)
  have afterSP : (afterSquare s).regs.get .rsp = s.regs.get .rsp := tableSP.trans sqSP
  have afterDst : (afterSquare s).regs.get .rbx = s.regs.get .rbx :=
    (table_register square i serial.live sqIndex _ (by decide) (by decide) (by decide)).trans sqDst
  have afterIndex : (afterSquare s).regs.get .r12 = BitVec.ofNat 64 i.val :=
    (table_register square i serial.live sqIndex _ (by decide) (by decide) (by decide)).trans sqIndex
  have nextPc : (afterSquare s).rip = (if exponent.testBit i.val then base + 0x6c#64 else base + 0x7e#64) := by
    change (execute tableCode square).rip = _
    rw [branch, sqPC]
    split <;> simp only [BitVec.add_assoc] <;> rfl
  have afterSrc : (afterSquare s).regs.get .r13 = s.regs.get .r13 :=
    (table_register square i serial.live sqIndex _ (by decide) (by decide) (by decide)).trans (kept 3)
  have restored : StackGrants a (afterSquare s) := by
    cases grants
    constructor <;> simp only [afterSP, afterSrc] <;> assumption
  have images := front.keeps_images code rights tr
  have joined : LinkedReplay base a s (afterProductsEvents s i) (afterProducts s i) ∧
      (afterProducts s i).rip = base + 0xa5#64 ∧ (afterProducts s i).ms = none ∧
      (afterProducts s i).regs.get .rsp = s.regs.get .rsp ∧ (afterProducts s i).regs.get .rbx = s.regs.get .rbx ∧
      (afterProducts s i).regs.get .r12 = BitVec.ofNat 64 i.val ∧
      (afterProducts s i).regs.get .r13 = s.regs.get .r13 ∧
        (exponent.testBit i.val = true → CalleeArgs .multiply (afterSquare s) ∧
          SerialResult (CallSite.multiply.callee (afterSquare s)) (CallSite.multiply.product (afterSquare s)) ∧
          (CallSite.multiply.product (afterSquare s)).regs.get .r13 = (afterSquare s).regs.get .r13) := by
    cases bit : exponent.testBit i.val with
    | false =>
      let next := afterSquare s
      have atCopy : next.rip = base + 0x7e#64 := by simpa [bit] using nextPc
      have effect := retain_effect next ready
      have copyPath := fragment_replay_observed retain_checked atCopy images.caller rights.caller
        (retain_grants ready restored) effect.live
      have advanced : (execute retainSquare next).rip = base + 0xa5#64 := by
        rw [linear_address next retainSquare (by decide +kernel) effect.live, atCopy, BitVec.add_assoc]
        rfl
      have path : LinkedReplay base a s (afterProductsEvents s i) (execute retainSquare next) := by
        simpa only [afterProductsEvents, bit, Bool.false_eq_true, if_false, next] using front.append copyPath
      simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using
        (show LinkedReplay base a s (afterProductsEvents s i) (execute retainSquare next) ∧ _ from
          ⟨path, advanced, effect.live, (effect.regs .rsp (by decide)).trans afterSP,
            (effect.regs .rbx (by decide)).trans afterDst, (effect.regs .r12 (by decide)).trans afterIndex,
            (effect.regs .r13 (by decide)).trans afterSrc, by intro yes; contradiction⟩)
    | true =>
      have next : (afterSquare s).rip = base + 0x6c#64 := by simpa [bit] using nextPc
      obtain ⟨tail, multiplication, back, saved⟩ := CallSite.multiply.execute_product next ready
        images.caller images.callee rights restored restored.inputApart
      let worked := CallSite.multiply.product (afterSquare s)
      have atJump : worked.rip = base + 0x7c#64 := by
        rw [show worked.rip = _ from back, BitVec.add_assoc]
        rfl
      have dest : canonical (worked.rip + BitVec.ofNat 64 2 + 39#64) = true := by
        rw [atJump, BitVec.add_assoc, BitVec.add_assoc]
        exact canonical_pc rights 165 (by decide)
      have jumped := step_jmp_rel (s := worked) (len := 2) 39#64 multiplication.live dest
      have jumpLive : (execute [skipCopy] worked).ms = none :=
        (congrArg Cpu.ms jumped).trans multiplication.live
      have jumpPath := fragment_replay_observed skip_copy_checked atJump
        (tail.keeps_code rights.caller images.caller) rights.caller ⟨⟨[], rfl, by simp⟩, trivial⟩ jumpLive
      have jumpPC : (step skipCopy worked).rip = base + 0xa5#64 := by
        change (step ⟨.jmp (.rel 39#64), 2⟩ worked).rip = _
        rw [congrArg Cpu.rip jumped, atJump]
        simp only [BitVec.add_assoc]
        rfl
      have nextArgs := CallSite.multiply.arguments ready next mulCanonical
      have keptSP := (product_stack nextArgs multiplication).trans afterSP
      have keptDst : worked.regs.get .rbx = s.regs.get .rbx := (saved (0 : Fin 6)).trans afterDst
      have keptIndex : worked.regs.get .r12 = BitVec.ofNat 64 i.val := (saved (2 : Fin 6)).trans afterIndex
      have regs : (step skipCopy worked).regs = worked.regs := by
        change (step ⟨.jmp (.rel 39#64), 2⟩ worked).regs = _
        rw [jumped]
      have path : LinkedReplay base a s (afterProductsEvents s i) (step skipCopy worked) := by
        simpa only [afterProductsEvents, bit, if_true, worked] using front.append (tail.append jumpPath)
      simpa only [afterProducts, bit, if_true] using
        (show LinkedReplay base a s (afterProductsEvents s i) (step skipCopy worked) ∧ _ from
          ⟨path, jumpPC, jumpLive, (congrArg (·.get .rsp) regs).trans keptSP,
            (congrArg (·.get .rbx) regs).trans keptDst, (congrArg (·.get .r12) regs).trans keptIndex,
            (congrArg (·.get .r13) regs).trans ((saved (3 : Fin 6)).trans afterSrc),
            fun _ => ⟨nextArgs, multiplication, saved (3 : Fin 6)⟩⟩)
  obtain ⟨before, atLatch, beforeLive, stack, dst, count, src, optional⟩ := joined
  have target : canonical ((afterProducts s i).rip - 103#64) = true := by
    rw [atLatch, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact canonical_pc rights 62 (by decide)
  have active := latch_live _ beforeLive target
  have paths := before.keeps_images code rights tr
  have latch := fragment_replay_observed round_control_decodes.2 atLatch paths.caller rights.caller
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ active
  obtain ⟨jump, counter, latchMem⟩ := latch_effect _ i beforeLive count target
  have stackUnchanged : (runRound s i).regs.get .rsp = (afterProducts s i).regs.get .rsp :=
    latch_register _ beforeLive _ (by decide)
  refine ⟨before.append latch, ?_, counter.trans (congrArg (· - 1#64) count),
    stackUnchanged.trans stack, (latch_register _ beforeLive _ (by decide)).trans dst,
    (latch_register _ beforeLive _ (by decide)).trans src, active,
    sqPC, kept (3 : Fin 6), sqIndex, front, nextPc, ready, atLatch, beforeLive, squareArgs, serial, optional, afterSrc, tableSP, tableMemory, stackUnchanged,
    latch_register _ beforeLive _ (by decide), latchMem⟩
  change (step continueRound (step decrement (afterProducts s i))).rip = _
  rw [jump, atLatch]
  split <;> simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl

end Crypto.X25519.Invert.X86_64
