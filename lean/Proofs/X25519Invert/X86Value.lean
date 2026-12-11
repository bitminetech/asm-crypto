import Proofs.X25519Invert.X86Loop
import Proofs.X25519Invert.ARM64EntryValue

namespace Crypto.X25519.Invert.X86_64

set_option maxRecDepth 16384

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Mul (reduceProduct)
open Crypto.X25519.Mul.Standard.X86_64 (SerialResult nthWord answer inputA inputB productStack writes writes_byteView)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ChaCha20.X86_64 (execute)
open EthLib.Base.ByteOrder (ofLE)

def accumulator (s : Cpu) := memoryWords s (s.regs.get .rsp + 32#64)
def squareWords (s : Cpu) := memoryWords s (s.regs.get .rsp)
def savedInput (s : Cpu) := memoryWords s (s.regs.get .r13)

def OutsideBody (sp p : Val) : Prop :=
  64 ≤ (p - (sp - 80#64)).toNat ∧ 8 ≤ (p - (sp - 8#64)).toNat ∧
  32 ≤ (p - sp).toNat ∧ 32 ≤ (p - (sp + 32#64)).toNat

def InputApart (s : Cpu) : Prop :=
  ∀ i < 32, OutsideBody (s.regs.get .rsp) (s.regs.get .r13 + BitVec.ofNat 64 i)

def CallSite.leftWords : CallSite → Cpu → Words
  | .square => accumulator
  | .multiply => squareWords

def CallSite.rightWords : CallSite → Cpu → Words
  | .square => accumulator
  | .multiply => savedInput

private theorem words_view (s : Cpu) (p : Val) : memoryWords s p = readWords (byteView s.mem) p := by
  simp [memoryWords, readWords, byteView_read64]

theorem product_stack {site : CallSite} {s : Cpu} (args : CalleeArgs site s)
    (effect : SerialResult (site.callee s) (site.product s)) : (site.product s).regs.get .rsp = s.regs.get .rsp := by
  rw [effect.stack, args.stack, BitVec.sub_add_cancel]

private theorem local_outside_link (p : Val) (off : Nat) (n : Nat) (hn : n < 32) (h : off = 0 ∨ off = 32) :
    8 ≤ (p + BitVec.ofNat 64 off + BitVec.ofNat 64 n - (p - 8#64)).toNat := by
  have same : p + BitVec.ofNat 64 off + BitVec.ofNat 64 n - (p - 8#64) =
      BitVec.ofNat 64 (off + n + 8) := by
    simp only [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
    rw [show p + BitVec.ofNat 64 off + BitVec.ofNat 64 n + (-p + 8#64) =
        (p + -p) + (BitVec.ofNat 64 off + BitVec.ofNat 64 n + 8#64) by ac_rfl,
      BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]
  rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + n + 8 < 2^64)]
  omega

private theorem words_before_call {site : CallSite} {s : Cpu} (args : CalleeArgs site s) (p : Val)
    (held : ∀ n < 32, 8 ≤ (p + BitVec.ofNat 64 n - (s.regs.get .rsp - 8#64)).toNat) :
    memoryWords (site.callee s) p = memoryWords s p := by
  rw [words_view, words_view, args.writesLink, byteView_write64]
  apply ARM64.readWords_of_cells
  intro n hn
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (held n hn)

set_option maxHeartbeats 500000 in
theorem CallSite.output_value (site : CallSite) (s : Cpu) (args : CalleeArgs site s)
    (effect : SerialResult (site.callee s) (site.product s)) (apart : InputApart s) :
    ofLE (memoryWords (site.product s) (s.regs.get .rsp + site.destOffset)).bytes =
      reduceProduct (ofLE (site.leftWords s).bytes * ofLE (site.rightWords s).bytes) := by
  have wrote : memoryWords (site.product s) (s.regs.get .rsp + site.destOffset) = answer (site.callee s) := by
    rw [words_view, effect.memory, args.dst, writes_byteView]
    have stores : writeWords (byteView (productStack (site.callee s))) (s.regs.get .rsp + site.destOffset)
        (nthWord (answer (site.callee s))) 4 =
        storeWords (byteView (productStack (site.callee s))) (s.regs.get .rsp + site.destOffset) (answer (site.callee s)) := by
      simp [writeWords, storeWords, nthWord]
    rw [stores]
    exact ARM64.read_store _ _ _
  have reference := product_exact (site.callee s)
  unfold inputA inputB at reference
  rw [args.left, args.right] at reference
  rw [wrote, reference, Nat.mul_comm]
  cases site
  · have before := words_before_call args (s.regs.get .rsp + 32#64)
      (fun n hn => local_outside_link _ 32 n hn (.inr rfl))
    change reduceProduct (ofLE (memoryWords (CallSite.square.callee s) (s.regs.get .rsp + 32#64)).bytes *
      ofLE (memoryWords (CallSite.square.callee s) (s.regs.get .rsp + 32#64)).bytes) =
      reduceProduct (ofLE (accumulator s).bytes * ofLE (accumulator s).bytes)
    exact congrArg₂ (fun x y : Words => reduceProduct (ofLE x.bytes * ofLE y.bytes)) before before
  · have left := words_before_call args (s.regs.get .rsp + BitVec.ofNat 64 0)
      (fun n hn => local_outside_link _ 0 n hn (.inl rfl))
    have right := words_before_call args (s.regs.get .r13) (fun n hn => (apart n hn).2.1)
    simp only [CallSite.leftOffset, CallSite.rightAddress, BitVec.add_zero] at left ⊢
    rw [left, right]
    rfl

theorem CallSite.product_frame (site : CallSite) (s : Cpu) (args : CalleeArgs site s)
    (effect : SerialResult (site.callee s) (site.product s)) (p : Val)
    (held : OutsideBody (s.regs.get .rsp) p) :
    (byteView (site.product s).mem).cells p = (byteView s.mem).cells p := by
  have output : 32 ≤ (p - (s.regs.get .rsp + site.destOffset)).toNat := by
    cases site
    · simpa only [CallSite.destOffset, BitVec.add_zero] using held.2.2.1
    · exact held.2.2.2
  rw [effect.memory, args.dst, writes_byteView, writeWords_outside _ _ _ _ _ output, productStack,
    writes_byteView, args.scratch, writeWords_outside _ _ _ _ _ held.1, args.writesLink, byteView_write64]
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ held.2.1

private theorem apart_transport {s out : Cpu} (sp : out.regs.get .rsp = s.regs.get .rsp)
    (ptr : out.regs.get .r13 = s.regs.get .r13) (apart : InputApart s) : InputApart out := by
  unfold InputApart
  rwa [sp, ptr]

private theorem input_of_cells {s out : Cpu} (ptr : out.regs.get .r13 = s.regs.get .r13)
    (held : ∀ n < 32, (byteView out.mem).cells (s.regs.get .r13 + BitVec.ofNat 64 n) =
      (byteView s.mem).cells (s.regs.get .r13 + BitVec.ofNat 64 n)) : savedInput out = savedInput s := by
  unfold savedInput
  rw [ptr, words_view, words_view]
  exact ARM64.readWords_of_cells held

private theorem round_input_of_products {s after : Cpu} (ptr : after.regs.get .r13 = s.regs.get .r13)
    (mem : after.mem = s.mem) : savedInput after = savedInput s :=
  input_of_cells ptr (fun p _ => congrArg (fun m => (byteView m).cells _) mem)

private theorem retain_copy_value (s : Cpu) (live : s.ms = none) (apart : InputApart s) :
    let out := execute retainSquare s
    savedInput out = savedInput s ∧ accumulator out = squareWords s := by
  have effect := retain_effect s live
  refine ⟨?_, ?_⟩
  · apply input_of_cells (effect.regs .r13 (by decide))
    intro n hn
    rw [effect.memory, Crypto.X25519.Mul.Standard.X86_64.writes_byteView]
    exact writeWords_outside _ _ _ _ _ (apart n hn).2.2.2
  · unfold accumulator
    rw [effect.regs .rsp (by decide), words_view, effect.memory, Crypto.X25519.Mul.Standard.X86_64.writes_byteView]
    simp only [Nat.zero_add]
    have store : writeWords (byteView s.mem) (s.regs.get .rsp + 32#64)
        (fun i => s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * i))) 4 =
        storeWords (byteView s.mem) (s.regs.get .rsp + 32#64) (squareWords s) := by
      simp [writeWords, storeWords, squareWords, memoryWords]
    rw [store]
    exact ARM64.read_store _ _ _

private theorem words_transport {s out : Cpu} (sp : out.regs.get .rsp = s.regs.get .rsp)
    (mem : out.mem = s.mem) :
    accumulator out = accumulator s ∧ squareWords out = squareWords s := by
  simp only [accumulator, squareWords, memoryWords, sp, mem, and_self]

theorem skip_copy_frame (s : Cpu) (live : s.ms = none) :
    (step skipCopy s).mem = s.mem ∧ (step skipCopy s).regs = s.regs := by
  by_cases target : canonical (s.rip + 2#64 + 39#64) = true
  · rw [show step skipCopy s = _ from step_jmp_rel (len := 2) 39#64 live target]
    exact ⟨rfl, rfl⟩
  · simp [skipCopy, step, Cpu.stopped, live, Cpu.setRipChecked, Cpu.halt, target]

private theorem product_input (site : CallSite) (s : Cpu) (args : CalleeArgs site s)
    (effect : SerialResult (site.callee s) (site.product s))
    (ptr : (site.product s).regs.get .r13 = s.regs.get .r13) (apart : InputApart s) :
    savedInput (site.product s) = savedInput s := by
  exact input_of_cells ptr (fun n hn => site.product_frame s args effect _ (apart n hn))

private theorem multiplied_value (a : Cpu) (args : CalleeArgs .multiply a)
    (effect : SerialResult (CallSite.multiply.callee a) (CallSite.multiply.product a))
    (ptr : (CallSite.multiply.product a).regs.get .r13 = a.regs.get .r13)
    (apart : InputApart a) :
    let out := step skipCopy (CallSite.multiply.product a)
    savedInput out = savedInput a ∧
      ofLE (accumulator out).bytes = reduceProduct (ofLE (squareWords a).bytes * ofLE (savedInput a).bytes) := by
  let worked := CallSite.multiply.product a
  have jumped := skip_copy_frame worked effect.live
  have preserved := product_input .multiply a args effect ptr apart
  have accu : ofLE (accumulator worked).bytes =
      reduceProduct (ofLE (squareWords a).bytes * ofLE (savedInput a).bytes) := by
    unfold accumulator
    rw [show worked.regs.get .rsp = a.regs.get .rsp from product_stack args effect]
    exact CallSite.multiply.output_value a args effect apart
  exact ⟨(round_input_of_products (congrArg (·.get .r13) jumped.2) jumped.1).trans preserved,
    (congrArg (fun w : Words => ofLE w.bytes)
      (words_transport (congrArg (·.get .rsp) jumped.2) jumped.1).1).trans accu⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
theorem round_value {base : Val} {a : Authority} {s : Cpu} {i : Fin 255} (checked : RoundExit base a s i)
    (apart : InputApart s) {original : Words} {rounds : Nat} (saved : savedInput s = original)
    (prior : ofLE (accumulator s).bytes =
      representativeRounds (ofLE original.bytes) rounds (exponent / 2 ^ (i.val + 1))) :
    InputApart (runRound s i) ∧ savedInput (runRound s i) = original ∧
      ofLE (accumulator (runRound s i)).bytes =
        representativeRounds (ofLE original.bytes) (rounds + 1) (exponent / 2 ^ i.val) := by
  let sq := CallSite.square.product s
  let a := afterSquare s
  have sp : sq.regs.get .rsp = s.regs.get .rsp := product_stack checked.squareArgs checked.squareSerial
  have squareAddr : (s.regs.get .rsp) + CallSite.square.destOffset = (s.regs.get .rsp) := by
    change (s.regs.get .rsp) + 0#64 = _
    exact BitVec.add_zero _
  have rawSquare := CallSite.square.output_value s checked.squareArgs checked.squareSerial apart
  rw [squareAddr] at rawSquare
  have square : ofLE (squareWords sq).bytes =
      reduceProduct (ofLE (accumulator s).bytes * ofLE (accumulator s).bytes) := by
    have words : squareWords sq = memoryWords sq (s.regs.get .rsp) :=
      congrArg (memoryWords sq) sp
    exact (congrArg (fun w : Words => ofLE w.bytes) words).trans rawSquare
  have aSP : a.regs.get .rsp = s.regs.get .rsp := checked.tableStack.trans sp
  have aApart : InputApart a := apart_transport (s := s) (out := a) aSP checked.tableSource apart
  have aValue : ofLE (squareWords a).bytes =
      reduceProduct (ofLE (accumulator s).bytes * ofLE (accumulator s).bytes) :=
    (congrArg (fun w : Words => ofLE w.bytes) (words_transport (s := sq) (out := a) checked.tableStack checked.tableMemory).2).trans square
  have aInput : savedInput a = original :=
    (round_input_of_products (checked.tableSource.trans checked.squareSource.symm) checked.tableMemory).trans
      ((product_input .square s checked.squareArgs checked.squareSerial checked.squareSource apart).trans saved)
  have afterSource : (runRound s i).regs.get .r13 = (afterProducts s i).regs.get .r13 :=
    latch_register (afterProducts s i) checked.latchLive .r13 (by decide)
  have retainInput := round_input_of_products (s := afterProducts s i) (after := runRound s i) afterSource checked.latchMemory
  have retainAcc := (words_transport (s := afterProducts s i) (out := runRound s i) checked.latchStack checked.latchMemory).1
  let e := exponent / 2 ^ i.val
  have half : e / 2 = exponent / 2 ^ (i.val + 1) := by unfold e; rw [Nat.div_div_eq_div_mul, pow_succ]
  have specBit : exponent.testBit i.val = decide (e % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have finalValue : ofLE (accumulator (afterProducts s i)).bytes =
      representativeRounds (ofLE original.bytes) (rounds + 1) e := by
    cases bit : exponent.testBit i.val
    · have moved := (retain_copy_value a checked.tableLive aApart).2
      have even : e % 2 ≠ 1 := of_decide_eq_false (specBit.symm.trans bit)
      simp only [afterProducts, bit, Bool.false_eq_true, if_false, a]
      rw [moved, aValue, prior, ← half, representativeRounds]
      simp only [if_neg even]
    · obtain ⟨args, effect, ptr⟩ := checked.optionalProduct bit
      have multiplied := (multiplied_value a args effect ptr aApart).2
      have odd : e % 2 = 1 := of_decide_eq_true (specBit.symm.trans bit)
      simp only [afterProducts, bit, if_true, a]
      rw [multiplied, aValue, aInput, prior, ← half, representativeRounds]
      simp only [if_pos odd]
  have inputKept : savedInput (afterProducts s i) = original := by
    cases bit : exponent.testBit i.val
    · simpa only [afterProducts, bit, Bool.false_eq_true, if_false, a] using
        (retain_copy_value a checked.tableLive aApart).1.trans aInput
    · obtain ⟨args, effect, ptr⟩ := checked.optionalProduct bit
      simpa only [afterProducts, bit, if_true, a] using (multiplied_value a args effect ptr aApart).1.trans aInput
  exact ⟨apart_transport checked.stack checked.source apart, retainInput.trans inputKept,
    (congrArg (fun w : Words => ofLE w.bytes) retainAcc).trans finalValue⟩

theorem loop_value {base : Val} {a : Authority} (s : Cpu) (n : Nat) (fits : n < 255)
    (pc : s.rip = base + 0x3e#64) (index : s.regs.get .r12 = BitVec.ofNat 64 n) (live : s.ms = none)
    (code : CodeState base s) (rights : CodeRights base a) (tr : TableRights base a) (grants : StackGrants a s)
    {original : Words} {rounds : Nat} (apart : InputApart s) (input : savedInput s = original)
    (chain : ofLE (accumulator s).bytes =
      representativeRounds (ofLE original.bytes) rounds (exponent / 2 ^ (n + 1))) :
    ofLE (accumulator (runLoop n fits s)).bytes =
      representativeRounds (ofLE original.bytes) (rounds + (n + 1)) exponent := by
  induction n generalizing s rounds with
  | zero =>
    have checked := round_replay s ⟨0, fits⟩ pc index live code rights tr grants
    simpa only [runLoop, Fin.val_zero, pow_zero, Nat.div_one] using (round_value checked apart input chain).2.2
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have checked := round_replay s i pc index live code rights tr grants
    obtain ⟨apart', input', chain'⟩ := round_value checked apart input chain
    have path := checked.path
    have counter : (runRound s i).regs.get .r12 = BitVec.ofNat 64 n := by
      rw [checked.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have newGrants : StackGrants a (runRound s i) := by
      exact grants.transport checked.stack checked.source
    have done := ih _ (by omega) (by simpa [i] using checked.pc) counter checked.live
      (path.keeps_images code rights tr) newGrants apart' input' chain'
    change ofLE (accumulator (runLoop n (by omega) (runRound s i))).bytes =
      representativeRounds (ofLE original.bytes) (rounds + (n + 1 + 1)) exponent
    rwa [show rounds + (n + 1 + 1) = (rounds + 1) + (n + 1) by omega]

end Crypto.X25519.Invert.X86_64
