import Proofs.BlsClearCofactor.ARMGrants

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsClearCofactor.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsG2Add.ARM64 (constantPool squaredPool squarePool oneRegion)
variable {base : Word} {c : Invocation base} {s : State} {a b d : Slot}
  {q r : EthLib.Cryptography.Bls.G2}

theorem double_location (base : Word) :
    target base .double = BlsG2Add.ARM64.doubleBase (target base .add) := by
  unfold target BlsG2Add.ARM64.doubleBase
  rw [BitVec.add_assoc]
  rfl

theorem arithmetic_pool {p : Word} (h : BlsG2Add.ARM64.constantsAt (target base .add) p) :
    constants base p := .inr (.inr (.inr (.inr (.inl h))))

theorem arithmetic_one {p : Word} (h : (oneRegion (target base .add)).Contains p) :
    constants base p := .inr (.inr (.inr (.inr (.inr h))))

def addResources (h : Nested c s .add) (x : s.readReg64 .x0 = loc c.cpu a)
    (y : s.readReg64 .x1 = loc c.cpu b) (z : s.readReg64 .x2 = loc c.cpu d)
    (ad : a ≠ d) (bd : b ≠ d) (dst : d ≠ .input)
    (left : Holds s.mem (loc c.cpu a) q) (right : Holds s.mem (loc c.cpu b) r) :
    BlsG2Add.ARM64.Resources (target base .add) := by
  let input (i : Bool) := if i then b else a
  have inputs (i : Bool) :
      BlsG2Add.source (BlsG2Add.ARM64.layout s) i = loc c.cpu (input i) := by
    cases i
    · exact x
    · exact y
  have sep (i : Bool) : d ≠ input i := by cases i; exact ad.symm; exact bd.symm
  have out : (BlsG2Add.ARM64.layout s).destination = loc c.cpu d := z
  exact {
    cpu := s, pc := h.pc, live := h.live
    code := fun i => h.code (.add i)
    codeValid := fun i => c.codeValid (.add i)
    stackValid := h.valid
    outputValid := by rw [out];exact c.layout.valid d
    stackOutput := by rw [out];exact h.apart d
    readStack := h.readStack
    writeStack := h.writeStack
    writeOutput := by rw [out];exact h.writeSlot dst
    aligned := h.aligned
    alignedBase := h.base_aligned
    alignedReturn := h.link
    alignedOutput := by rw [out];exact c.layout.aligned d
    sourceValid := fun i => by rw [inputs];exact c.layout.valid (input i)
    disjoint := fun i => by rw [inputs,out];exact c.layout.apart d _ (sep i)
    stackSource := fun i => by rw [inputs];exact h.apart (input i)
    readSource := fun i => by rw [inputs];exact h.readSlot (input i)
    alignedSource := fun i => by rw [inputs];exact c.layout.aligned (input i)
    canonical := by
      intro i j
      unfold BlsG2Add.inputValue BlsG2Add.inputSlot
      rw [inputs]
      cases i
      · exact left.canonical j
      · exact right.canonical j
    stackCode := fun i => h.publicStack (fun _ hit => .inl ⟨.add i,hit⟩)
    outCode := by rw [out];exact fun i => h.publicSlot dst (fun _ hit => .inl ⟨.add i,hit⟩)
    poolValid := h.tables.add.poolValid
    squaredValid := h.tables.add.squaredValid
    modulusMatches := h.tables.add.modulusMatches
    inverseMatches := h.tables.add.inverseMatches
    squaredMatches := h.tables.add.squaredMatches
    squarePoolValid := h.tables.add.squarePoolValid
    squareModuli := h.tables.add.squareModuli
    squareInverse := h.tables.add.squareInverse
    oneValid := h.tables.add.oneValid
    oneMatches := h.tables.add.oneMatches
    stackPool := h.publicStack (fun _ hit => .inr (.inl (arithmetic_pool (.inl hit))))
    outPool := by rw [out];exact h.publicSlot dst (fun _ hit => .inr (.inl (arithmetic_pool (.inl hit))))
    readPool := fun p hit => h.readPool p (arithmetic_pool (.inl hit))
    stackSquared := h.publicStack (fun _ hit => .inr (.inl (arithmetic_pool (.inr (.inl hit)))))
    outSquared := by rw [out];exact h.publicSlot dst (fun _ hit => .inr (.inl (arithmetic_pool (.inr (.inl hit)))))
    readSquared := fun p hit => h.readPool p (arithmetic_pool (.inr (.inl hit)))
    stackSquarePool := fun i => h.publicStack (fun _ hit => .inr (.inl (arithmetic_pool (.inr (.inr ⟨i,hit⟩)))))
    outSquarePool := by rw [out];exact fun i => h.publicSlot dst (fun _ hit => .inr (.inl (arithmetic_pool (.inr (.inr ⟨i,hit⟩)))))
    readSquarePool := fun i => fun p hit => h.readPool p (arithmetic_pool (.inr (.inr ⟨i,hit⟩)))
    stackOne := h.publicStack (fun _ hit => .inr (.inl (arithmetic_one hit)))
    outOne := by rw [out];exact h.publicSlot dst (fun _ hit => .inr (.inl (arithmetic_one hit)))
    readOne := fun p hit => h.readPool p (arithmetic_one hit)
  }

def doubleResources (h : Nested c s .double) (x : s.readReg64 .x0 = loc c.cpu a)
    (z : s.readReg64 .x1 = loc c.cpu d)
    (ad : a ≠ d) (dst : d ≠ .input)
    (left : Holds s.mem (loc c.cpu a) q) :
    BlsG2Double.ARM64.Resources (target base .double) := by
  have src : (BlsG2Double.ARM64.layout s).source = loc c.cpu a := x
  have out : (BlsG2Double.ARM64.layout s).destination = loc c.cpu d := z
  exact {
    cpu := s, pc := h.pc, live := h.live
    code := by
      intro i
      change (i.program (target base .double)).CodeLoaded s.mem
      rw [double_location]
      exact h.code (.add (.child i))
    codeValid := by rw [double_location];exact fun i => c.codeValid (.add (.child i))
    stackValid := h.valid
    outputValid := by rw [out];exact c.layout.valid d
    stackOutput := by rw [out];exact h.apart d
    readStack := h.readStack
    writeStack := h.writeStack
    writeOutput := by rw [out];exact h.writeSlot dst
    aligned := h.aligned
    alignedBase := h.base_aligned
    alignedReturn := h.link
    alignedOutput := by rw [out];exact c.layout.aligned d
    sourceValid := by rw [src];exact c.layout.valid a
    aliases := by rw [src,out];exact c.layout.apart d a ad.symm
    stackSource := by rw [src];exact h.apart a
    readSource := by rw [src];exact h.readSlot a
    alignedSource := by rw [src];exact c.layout.aligned a
    canonical := by
      intro i
      unfold BlsG2Double.inputValue BlsG2Double.inputSlot
      rw [src]
      exact left.canonical i
    stackCode := by rw [double_location];exact fun i => h.publicStack (fun _ hit => .inl ⟨.add (.child i),hit⟩)
    outCode := by rw [out,double_location];exact fun i => h.publicSlot dst (fun _ hit => .inl ⟨.add (.child i),hit⟩)
    poolValid := by rw [double_location];exact h.tables.add.poolValid
    squaredValid := by rw [double_location];exact h.tables.add.squaredValid
    modulusMatches := by rw [double_location];exact h.tables.add.modulusMatches
    inverseMatches := by rw [double_location];exact h.tables.add.inverseMatches
    squaredMatches := by rw [double_location];exact h.tables.add.squaredMatches
    squarePoolValid := by rw [double_location];exact h.tables.add.squarePoolValid
    squareModuli := by rw [double_location];exact h.tables.add.squareModuli
    squareInverse := by rw [double_location];exact h.tables.add.squareInverse
    stackPool := by rw [double_location];exact h.publicStack (fun _ hit => .inr (.inl (arithmetic_pool (.inl hit))))
    outPool := by rw [out,double_location];exact h.publicSlot dst (fun _ hit => .inr (.inl (arithmetic_pool (.inl hit))))
    readPool := by rw [double_location];exact fun p hit => h.readPool p (arithmetic_pool (.inl hit))
    stackSquared := by rw [double_location];exact h.publicStack (fun _ hit => .inr (.inl (arithmetic_pool (.inr (.inl hit)))))
    outSquared := by rw [out,double_location];exact h.publicSlot dst (fun _ hit => .inr (.inl (arithmetic_pool (.inr (.inl hit)))))
    readSquared := by rw [double_location];exact fun p hit => h.readPool p (arithmetic_pool (.inr (.inl hit)))
    stackSquarePool := by rw [double_location];exact fun i => h.publicStack (fun _ hit => .inr (.inl (arithmetic_pool (.inr (.inr ⟨i,hit⟩)))))
    outSquarePool := by rw [out,double_location];exact fun i => h.publicSlot dst (fun _ hit => .inr (.inl (arithmetic_pool (.inr (.inr ⟨i,hit⟩)))))
    readSquarePool := by rw [double_location];exact fun i => fun p hit => h.readPool p (arithmetic_pool (.inr (.inr ⟨i,hit⟩)))
  }

end Crypto.BlsClearCofactor.ARM64
