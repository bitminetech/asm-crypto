import Proofs.X25519Invert.RISCV64Loop
import Proofs.X25519Invert.ARM64EntryValue

namespace Crypto.X25519.Invert.RISCV64

set_option maxRecDepth 16384

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Mul (reduceProduct)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Add.ARM64 (storeWords readWords)
open Crypto.X25519.Mul.Standard.RISCV64 (SerialResult inputA inputB answer nthWord stackImage stackBase serial_effect)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open EthLib.Base.ByteOrder (ofLE)

def savedInput (s : CPU) := memoryWords s (s.reg 19#5)
def accumulator (s : CPU) := memoryWords s (s.reg 2#5 + 32#64)
def squareWords (s : CPU) := memoryWords s (s.reg 2#5)

def InputApart (s : CPU) : Prop :=
  ∀ i < 32, OutsideBody (s.reg 2#5) (s.reg 19#5 + BitVec.ofNat 64 i)

def CallSite.leftWords : CallSite → CPU → Words
  | .square => accumulator
  | .multiply => squareWords

def CallSite.rightWords : CallSite → CPU → Words
  | .square => accumulator
  | .multiply => savedInput

private theorem CallSite.layout (site : CallSite) (s : CPU) :
    let called := site.callee s
    called.mem = s.mem ∧ called.reg 2#5 = s.reg 2#5 ∧
      called.reg 10#5 = s.reg 2#5 + site.leftOffset ∧
      called.reg 11#5 = site.rightAddress s ∧ called.reg 12#5 = s.reg 2#5 + site.destOffset := by
  obtain ⟨_, first, second, third, mem, stable⟩ := site.prepare_effect s
  refine ⟨?_, (site.enter_keeps _ _ (by decide)).trans (stable _ (by decide) (by decide) (by decide)),
    (site.enter_keeps _ _ (by decide)).trans first, (site.enter_keeps _ _ (by decide)).trans second,
    (site.enter_keeps _ _ (by decide)).trans third⟩
  change (site.enter (site.prepare s)).mem = _
  rw [site.effect]
  exact mem

theorem CallSite.product_value (site : CallSite) (s : CPU) (serial : SerialResult (site.callee s) (site.product s)) :
    ofLE (memoryWords (site.product s) (s.reg 2#5 + site.destOffset)).bytes =
    reduceProduct (ofLE (site.leftWords s).bytes * ofLE (site.rightWords s).bytes) := by
  obtain ⟨mem, _, left, right, output⟩ := site.layout s
  have value := product_exact (site.callee s)
  have wrote : memoryWords (site.product s) (s.reg 2#5 + site.destOffset) = answer (site.callee s) := by
    unfold memoryWords
    rw [serial.memory, output]
    have stored : writeWords (stackImage (site.callee s)) (s.reg 2#5 + site.destOffset)
        (nthWord (answer (site.callee s))) 4 =
        storeWords (stackImage (site.callee s)) (s.reg 2#5 + site.destOffset) (answer (site.callee s)) := by
      simp [nthWord, storeWords, writeWords]
    rw [stored]
    exact ARM64.read_store _ _ _
  rw [wrote]
  change ofLE (answer (site.callee s)).bytes =
    reduceProduct (ofLE (memoryWords (site.callee s) ((site.callee s).reg 10#5)).bytes *
      ofLE (memoryWords (site.callee s) ((site.callee s).reg 11#5)).bytes) at value
  rw [left, right] at value
  simp only [memoryWords, mem] at value
  cases site
  · exact value
  · simpa only [CallSite.leftOffset, BitVec.add_zero] using value

private theorem source_transport {s out : CPU} (sp : out.reg 2#5 = s.reg 2#5)
    (ptr : out.reg 19#5 = s.reg 19#5) (ap : InputApart s) : InputApart out := by
  unfold InputApart
  rwa [sp, ptr]

private theorem input_of_cells {s out : CPU} (ptr : out.reg 19#5 = s.reg 19#5)
    (held : ∀ n < 32, out.mem.cells (s.reg 19#5 + BitVec.ofNat 64 n) = s.mem.cells (s.reg 19#5 + BitVec.ofNat 64 n)) :
    savedInput out = savedInput s := by
  unfold savedInput memoryWords
  rw [ptr]
  exact ARM64.readWords_of_cells held

private theorem copy_value (s : CPU) : accumulator (execute retainSquare s) = squareWords s := by
  have copied := retain_effect s
  unfold accumulator memoryWords
  rw [copied.regs 2#5 (by decide), copied.memory]
  have stored : writeWords s.mem (s.reg 2#5 + 32#64)
      (fun i => s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (0 + 8 * i))) 4 =
      storeWords s.mem (s.reg 2#5 + 32#64) (squareWords s) := by
    simp [writeWords, storeWords, squareWords, memoryWords]
  rw [stored]
  exact ARM64.read_store _ _ _

private theorem words_transport {s out : CPU} (sp : out.reg 2#5 = s.reg 2#5) (mem : out.mem = s.mem) :
    accumulator out = accumulator s ∧ squareWords out = squareWords s := by
  simp only [accumulator, squareWords, memoryWords, sp, mem, and_self]

private theorem multiplied_value (a : CPU) :
    ofLE (accumulator (skipCopy.step (CallSite.multiply.product a))).bytes =
      reduceProduct (ofLE (squareWords a).bytes * ofLE (savedInput a).bytes) := by
  let out := CallSite.multiply.product a
  have serial := serial_effect (CallSite.multiply.callee a)
  have sp : out.reg 2#5 = a.reg 2#5 := (CallSite.multiply.frame a serial).stack
  have move := (words_transport (s := out) (out := skipCopy.step out) rfl rfl).1
  have value : ofLE (accumulator out).bytes =
      reduceProduct (ofLE (squareWords a).bytes * ofLE (savedInput a).bytes) := by
    unfold accumulator
    rw [sp]
    exact CallSite.multiply.product_value a serial
  exact (congrArg (fun w : Words => ofLE w.bytes) move).trans value

set_option maxHeartbeats 700000 in
theorem round_value {base : Addr} {s : CPU} {i : Fin 255} (checked : RoundExit base s i)
    (apart : InputApart s) {original : Words} {rounds : Nat} (input : savedInput s = original)
    (prior : ofLE (accumulator s).bytes =
      representativeRounds (ofLE original.bytes) rounds (exponent / 2 ^ (i.val + 1))) :
    InputApart (runRound s i) ∧ savedInput (runRound s i) = original ∧
      ofLE (accumulator (runRound s i)).bytes =
        representativeRounds (ofLE original.bytes) (rounds + 1) (exponent / 2 ^ i.val) := by
  let sq := CallSite.square.product s
  let a := afterSquare s
  have serial := serial_effect (CallSite.square.callee s)
  have sp : sq.reg 2#5 = s.reg 2#5 := (CallSite.square.frame s serial).stack
  have squareAddr : (s.reg 2#5) + CallSite.square.destOffset = (s.reg 2#5) := by
    change (s.reg 2#5) + 0#64 = _
    exact BitVec.add_zero _
  have rawSquare := CallSite.square.product_value s serial
  rw [squareAddr] at rawSquare
  have square : ofLE (squareWords sq).bytes =
      reduceProduct (ofLE (accumulator s).bytes * ofLE (accumulator s).bytes) := by
    have words : squareWords sq = memoryWords sq (s.reg 2#5) :=
      congrArg (memoryWords sq) sp
    exact (congrArg (fun w : Words => ofLE w.bytes) words).trans rawSquare
  obtain ⟨_, mem, regs⟩ := table_effect sq i checked.squareIndex checked.tableValue
  have aValue := (congrArg (fun w : Words => ofLE w.bytes)
    (words_transport (s := sq) (out := a) (regs 2#5 (by decide) (by decide)) mem).2).trans square
  have ptr := CallSite.square.product_keeps s 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have aPtr : a.reg 19#5 = s.reg 19#5 := (regs 19#5 (by decide) (by decide)).trans ptr
  have aInput : savedInput a = original := by
    apply Eq.trans _ input
    apply input_of_cells aPtr
    intro n hn
    have aMem : a.mem = sq.mem := mem
    rw [aMem]
    exact (CallSite.square.frame s serial).outside _ (apart n hn)
  have before : (afterProducts s i).reg 19#5 = s.reg 19#5 := by
    cases bit : exponent.testBit i.val
    · have effect := retain_effect a
      simpa only [afterProducts, bit, Bool.false_eq_true, if_false, a] using (effect.regs 19#5 (by decide)).trans aPtr
    · have keeps := CallSite.multiply.product_keeps a 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)
      have jump : (skipCopy.step (CallSite.multiply.product a)).reg 19#5 = (CallSite.multiply.product a).reg 19#5 := rfl
      simpa only [afterProducts, bit, if_true, a] using jump.trans (keeps.trans aPtr)
  have finalPtr := (latch_keeps (afterProducts s i) 19#5 (by decide)).trans before
  have finalInput : savedInput (runRound s i) = original :=
    (input_of_cells finalPtr (fun n hn => checked.frame.outside _ (apart n hn))).trans input
  have latchMemory : (runRound s i).mem = (afterProducts s i).mem := (latch_effect _ i checked.latchIndex).2.2
  have latchSP : (runRound s i).reg 2#5 = (afterProducts s i).reg 2#5 := latch_keeps _ 2#5 (by decide)
  let e := exponent / 2 ^ i.val
  have half : e / 2 = exponent / 2 ^ (i.val + 1) := by unfold e; rw [Nat.div_div_eq_div_mul, pow_succ]
  have specBit : exponent.testBit i.val = decide (e % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  refine ⟨source_transport checked.frame.stack finalPtr apart, finalInput, ?_⟩
  rw [(words_transport latchSP latchMemory).1]
  change _ = representativeRounds (ofLE original.bytes) (rounds + 1) e
  cases bit : exponent.testBit i.val
  · have even : e % 2 ≠ 1 := of_decide_eq_false (specBit.symm.trans bit)
    simp only [afterProducts, bit, Bool.false_eq_true, if_false]
    rw [copy_value, aValue, prior, ← half, representativeRounds]
    simp only [if_neg even]
  · have odd : e % 2 = 1 := of_decide_eq_true (specBit.symm.trans bit)
    simp only [afterProducts, bit, if_true]
    rw [multiplied_value, aValue, aInput, prior, ← half, representativeRounds]
    simp only [if_pos odd]

theorem loop_value {base : Addr} (s : CPU) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x2e#64) (index : s.reg 18#5 = BitVec.ofNat 64 n)
    (code : LinkedCodeLoaded base s.mem) (rights : CodeRights base s) (table : TableLoaded base s.mem)
    (aligned : base.toNat % 8 = 0) (grants : StackGrants s) {original : Words} {rounds : Nat}
    (apart : InputApart s) (input : savedInput s = original)
    (chain : ofLE (accumulator s).bytes =
      representativeRounds (ofLE original.bytes) rounds (exponent / 2 ^ (n + 1))) :
    ofLE (accumulator (runLoop n fits s)).bytes =
      representativeRounds (ofLE original.bytes) (rounds + (n + 1)) exponent := by
  induction n generalizing s rounds with
  | zero =>
    have checked := round_replay s ⟨0, fits⟩ pc index code rights table aligned grants
    simpa only [runLoop, Fin.val_zero, pow_zero, Nat.div_one] using (round_value checked apart input chain).2.2
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have checked := round_replay s i pc index code rights table aligned grants
    obtain ⟨apart', input', chain'⟩ := round_value checked apart input chain
    have path := checked.path
    have counter : (runRound s i).reg 18#5 = BitVec.ofNat 64 n := by
      rw [checked.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have done := ih _ (by omega) (by simpa [i] using checked.pc) counter (path.keeps_code code)
      (path.keeps_code_rights rights) (path.keeps_table table) checked.grants apart' input' chain'
    change ofLE (accumulator (runLoop n (by omega) (runRound s i))).bytes =
      representativeRounds (ofLE original.bytes) (rounds + (n + 1 + 1)) exponent
    rwa [show rounds + (n + 1 + 1) = (rounds + 1) + (n + 1) by omega]

theorem loop_status {base : Addr} (s : CPU) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x2e#64) (index : s.reg 18#5 = BitVec.ofNat 64 n)
    (code : LinkedCodeLoaded base s.mem) (rights : CodeRights base s) (table : TableLoaded base s.mem)
    (aligned : base.toNat % 8 = 0) (grants : StackGrants s) :
    (runLoop n fits s).reg 10#5 = 0 := by
  induction n generalizing s with
  | zero =>
    let i : Fin 255 := ⟨0, fits⟩
    have bit : exponent.testBit i.val = true := by change exponent.testBit 0 = true; decide +kernel
    have held : (runRound s i).reg 10#5 = (afterProducts s i).reg 10#5 :=
      latch_keeps (afterProducts s i) _ (by decide)
    have status : (afterProducts s i).reg 10#5 = 0 := by
      simp only [afterProducts, bit, if_true]
      exact (serial_effect (CallSite.multiply.callee (afterSquare s))).success
    exact held.trans status
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have round := round_replay s i pc index code rights table aligned grants
    have counter : (runRound s i).reg 18#5 = BitVec.ofNat 64 n := by
      rw [round.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    exact ih _ (by omega) (by simpa [i] using round.pc) counter
      (round.path.keeps_code code) (round.path.keeps_code_rights rights) (round.path.keeps_table table) round.grants

end Crypto.X25519.Invert.RISCV64
