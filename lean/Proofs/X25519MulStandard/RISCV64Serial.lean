import Proofs.X25519MulStandard.RISCV64Entry
import Proofs.X25519MulStandard.RISCV64Sum
import Proofs.X25519MulStandard.RISCV64Fold
import Proofs.X25519MulStandard.ARM64Serial

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add (Word Words ofLE_words addLimbs addLastCarry38)
open Crypto.X25519.Add.RISCV64 (frame scalar execute_append resultWords memoryWords flagValue)
open Crypto.X25519.MulA24 (reduceWide)

def stackImage (s : CPU) : Memory :=
  Crypto.HMACSHA256.ARM64.writeWords s.mem (stackBase s) (productWord (inputA s) (inputB s)) 8

def answer (s : CPU) : Words :=
  addLastCarry38 (reduceWide (addScaledLow (lowProductWords (inputA s) (inputB s))
    (highProductWords (inputA s) (inputB s))))

theorem answer_reference (s : CPU) :
    RepresentsProduct (inputA s).bytes (inputB s).bytes (answer s).bytes := by
  unfold RepresentsProduct answer
  rw [ofLE_words, finish_scaled_value, product_words_value, reduction_residue]
  simp only [productReference, ofLE_words]

def nthWord (w : Words) : Nat → Word
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

def wideRegisters (s : CPU) : Words × Word := (resultWords s, s.reg 28#5)

private theorem written (s : CPU) :
    let t := execute stores s
    t.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 12#5) (nthWord (resultWords s)) 4 ∧
      ∀ r, t.reg r = s.reg r := by
  refine ⟨?_, fun _ => rfl⟩
  simp [stores, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, resultWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord]

private theorem returned (s : CPU) :
    let t := execute exit s
    t.mem = s.mem ∧ t.pc = s.reg 1#5 &&& ~~~1#64 ∧ t.reg 2#5 = s.reg 2#5 + 64 ∧ t.reg 10#5 = 0 := by
  simp (config := {decide := true}) [exit, clear, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  change ((((s.advance 2).put 2#5 (s.reg 2#5 + 64#64)).advance 2).put 10#5 0).reg 2#5 = _ ∧
    ((((s.advance 2).put 2#5 (s.reg 2#5 + 64#64)).advance 2).put 10#5 0).reg 10#5 = _
  simp (config := {decide := true})

structure ReductionHeld (s t : CPU) : Prop where
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  target : t.reg 12#5 = s.reg 12#5
  ret : t.reg 1#5 = s.reg 1#5

theorem ReductionHeld.trans {s t u : CPU} (st : ReductionHeld s t) (tu : ReductionHeld t u) :
    ReductionHeld s u := ⟨tu.memory.trans st.memory, tu.stack.trans st.stack,
      tu.target.trans st.target, tu.ret.trans st.ret⟩

private theorem clear_sum (s : CPU) :
    let t := execute [clear 29] s
    t.reg 29#5 = flagValue false ∧ wideRegisters t = wideRegisters s ∧
      t.reg 17#5 = s.reg 17#5 ∧ ReductionHeld s t := by
  have z : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  refine ⟨?_, ?_, ?_, ⟨rfl,?_,?_,?_⟩⟩ <;>
    simp (config := {decide := true}) [clear, scalar, wideRegisters, resultWords, flagValue, execute,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, z]

private theorem update_top (s : CPU) :
    let t := execute [add 28 29] s
    wideRegisters t = (resultWords s, s.reg 28#5 + s.reg 29#5) ∧
      t.reg 17#5 = s.reg 17#5 ∧ ReductionHeld s t := by
  refine ⟨?_, ?_, ⟨rfl,?_,?_,?_⟩⟩ <;>
    simp (config := {decide := true}) [add, scalar, wideRegisters, resultWords, execute, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]

attribute [local irreducible] execute

theorem sum_low (s : CPU) :
    let t := execute sumLow s
    let result := addLimbs (resultWords s) (memoryWords s (s.reg 2#5))
    wideRegisters t = (result.1, s.reg 28#5 + flagValue result.2) ∧
      t.reg 17#5 = s.reg 17#5 ∧ ReductionHeld s t := by
  let a := execute [clear 29] s
  let b := execute sumMiddle a
  obtain ⟨cZero,cWide,cFactor,cHeld⟩ := clear_sum s
  obtain ⟨sum, frame⟩ := sum_effect a cZero
  obtain ⟨res, factor, held⟩ := update_top b
  have lo := congrArg Prod.fst cWide
  have hi := congrArg Prod.snd cWide
  change resultWords a = _ at lo
  change a.reg 28#5 = _ at hi
  have kept : ReductionHeld a b :=
    ⟨frame.1, frame.2 2 (by decide), frame.2 12 (by decide), frame.2 1 (by decide)⟩
  have outEq := congrArg Prod.fst sum
  have carryEq := congrArg Prod.snd sum
  change resultWords b = _ at outEq
  change b.reg 29#5 = _ at carryEq
  have code : sumLow = [clear 29] ++ sumMiddle ++ [add 28 29] := by rfl
  rw [code]
  simp only [execute_append]
  refine ⟨?_, factor.trans ((frame.2 17 (by decide)).trans cFactor), cHeld.trans (kept.trans held)⟩
  have data : memoryWords a (a.reg 2#5) = memoryWords s (s.reg 2#5) := by
    have same : a.mem = s.mem := cHeld.memory
    have stack : a.reg 2#5 = s.reg 2#5 := cHeld.stack
    simp only [memoryWords, stack, same]
  have bTop : b.reg 28#5 = a.reg 28#5 := frame.2 28 (by decide)
  rw [res, outEq, carryEq, lo, bTop, hi, data]
  rfl

structure SerialResult (s t : CPU) : Prop where
  memory : t.mem = Crypto.HMACSHA256.ARM64.writeWords (stackImage s) (s.reg 12#5) (nthWord (answer s)) 4
  stack : t.reg 2#5 = s.reg 2#5
  ret : t.pc = s.reg 1#5 &&& ~~~1#64
  success : t.reg 10#5 = 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem serial_effect (s : CPU) : SerialResult s (execute program s) := by
  let a := execute entry s
  let b := execute product a
  let c := execute scale b
  let d := execute sumLow c
  let e := execute foldTop d
  let f := execute foldLast e
  let g := execute stores f
  have hA : EntryResult s a := entry_effect s
  obtain ⟨bMem, bHeld⟩ := product_effect a hA.accumulator
  have productMemory : b.mem = stackImage s := by
    rw [bMem, hA.memory, hA.stack, hA.left, hA.right]
    rfl
  have sp : b.reg 2#5 = stackBase s := (bHeld 2 (by decide)).trans hA.stack
  obtain ⟨cWide, cFactor, cFrame⟩ := scale_effect b
  have cHeld : ReductionHeld b c := ⟨cFrame.1, cFrame.2 2 (by decide), cFrame.2 12 (by decide), cFrame.2 1 (by decide)⟩
  have halves := Crypto.X25519.Mul.Standard.ARM64.stack_words s.mem (stackBase s) (inputA s) (inputB s)
  have hiWords : memoryWords b (b.reg 2#5 + 32) = highProductWords (inputA s) (inputB s) := by
    rw [sp]
    simp only [memoryWords, productMemory]
    exact halves.2
  have loWords : memoryWords c (c.reg 2#5) = lowProductWords (inputA s) (inputB s) := by
    rw [cHeld.stack, sp]
    have same : c.mem = stackImage s := cHeld.memory.trans productMemory
    simp only [memoryWords, same]
    exact halves.1
  have cExact : wideRegisters c = scale38Limbs (highProductWords (inputA s) (inputB s)) := by
    rw [wideRegisters, cWide, hiWords]
  obtain ⟨dWide, dFactor, dHeld⟩ := sum_low c
  have dExact : wideRegisters d =
      addScaledLow (lowProductWords (inputA s) (inputB s)) (highProductWords (inputA s) (inputB s)) := by
    have cLow := congrArg Prod.fst cExact
    have cHigh := congrArg Prod.snd cExact
    change resultWords c = _ at cLow
    change c.reg 28#5 = _ at cHigh
    rw [dWide, cLow, cHigh, loWords]
    rfl
  obtain ⟨eValue, eFactor, eFrame⟩ := fold_top_effect d (dFactor.trans cFactor)
  have eHeld : ReductionHeld d e :=
    ⟨eFrame.1, eFrame.2 2 (by decide), eFrame.2 12 (by decide), eFrame.2 1 (by decide)⟩
  let arithmetic := reduceWide (wideRegisters d)
  have eCarry : e.reg 5#5 = flagValue arithmetic.2 := congrArg Prod.snd eValue
  have eWords : resultWords e = arithmetic.1 := congrArg Prod.fst eValue
  obtain ⟨fValue, fFrame⟩ := fold_last_effect e arithmetic.2 eFactor eCarry
  have fHeld : ReductionHeld e f :=
    ⟨fFrame.1, fFrame.2 2 (by decide), fFrame.2 12 (by decide), fFrame.2 1 (by decide)⟩
  have total := cHeld.trans (dHeld.trans (eHeld.trans fHeld))
  obtain ⟨gMem, gReg⟩ := written f
  obtain ⟨retMem, retPC, retSP, success⟩ := returned g
  simp only [program, execute_append]
  change SerialResult s (execute exit g)
  constructor
  · have bTarget : b.reg 12#5 = a.reg 12#5 := bHeld _ (by decide)
    have aTarget : a.reg 12#5 = s.reg 12#5 := hA.target
    rw [retMem, gMem, total.memory, total.target, bTarget, aTarget, productMemory,
      fValue, eWords]
    change Crypto.HMACSHA256.ARM64.writeWords _ _ (nthWord (addLastCarry38 (reduceWide (wideRegisters d)))) 4 = _
    rw [dExact]
    rfl
  · have gSP : g.reg 2#5 = f.reg 2#5 := gReg _
    rw [retSP, gSP, total.stack, sp, stackBase, BitVec.sub_add_cancel]
    rfl
  · have gLink : g.reg 1#5 = f.reg 1#5 := gReg _
    have bLink : b.reg 1#5 = a.reg 1#5 := bHeld _ (by decide)
    have aLink : a.reg 1#5 = s.reg 1#5 := hA.ret
    rw [retPC, gLink, total.ret, bLink, aLink]
  · exact success

end Crypto.X25519.Mul.Standard.RISCV64
