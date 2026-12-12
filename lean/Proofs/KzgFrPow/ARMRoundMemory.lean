import Proofs.KzgFrPow.ARMInvocation
import Proofs.KzgFrPow.ARMLinkedProduct
import Proofs.KzgFrInverse.ARMLimbMemory

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.Kzg.FrInverse.ARM64 (read_block write_block write_read_other write_limbs_other written_limbs)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse referenceValue)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)

def activeScratch (s : State) : Region := ⟨s.sp, 96⟩
def slot (s : State) (off : Nat) : Region := regionSlice (activeScratch s) off 32

def left (p : Product) (s : State) := slot s p.leftOffset.toNat
def right (p : Product) (s : State) := slot s p.rightOffset.toNat
def output (p : Product) (s : State) := slot s p.outputOffset.toNat

structure RoundMemory (base : Word) (s : State) : Prop where
  locals : (activeScratch s).Valid
  readLocals : ∀ p, (activeScratch s).Contains p → s.mem.canRead p 1 = true
  writeLocals : ∀ p, (activeScratch s).Contains p → s.mem.canWrite p 1 = true
  constants : (constantsRegion base).Valid
  separate : (activeScratch s).Disjoint (constantsRegion base)
  readConstants : ∀ p, (constantsRegion base).Contains p → s.mem.canRead p 1 = true
  modulusMatch : readLimbs s.mem (constantsRegion base).base = modulusWords
  inverseMatch : s.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse

theorem RoundMemory.keep {base : Word} {s t : State} (m : RoundMemory base s)
    (sp : t.sp = s.sp) (memory : t.mem = s.mem) : RoundMemory base t := by
  have eq : activeScratch t = activeScratch s := congrArg (fun x => (⟨x, 96⟩ : Region)) sp
  exact ⟨eq.symm ▸ m.locals, fun p hit => memory.symm ▸ m.readLocals p (eq ▸ hit),
    fun p hit => memory.symm ▸ m.writeLocals p (eq ▸ hit), m.constants, eq.symm ▸ m.separate,
    memory.symm ▸ m.readConstants, memory.symm ▸ m.modulusMatch, memory.symm ▸ m.inverseMatch⟩

theorem RoundMemory.valid {base : Word} {s : State} (m : RoundMemory base s) (off : Nat)
    (fit : off + 32 ≤ 96) : (slot s off).Valid :=
  regionSlice_valid _ _ _ m.locals fit

theorem RoundMemory.readable {base : Word} {s : State} (m : RoundMemory base s) (off : Nat)
    (fit : off + 32 ≤ 96) : ReadBlock s.mem (slot s off).base :=
  read_block _ _ (m.valid off fit)
    (fun p inSlot => m.readLocals p (regionSlice_inside _ _ _ m.locals fit p inSlot)) (by exact Nat.le_refl _)

theorem RoundMemory.writable {base : Word} {s : State} (m : RoundMemory base s) (off : Nat)
    (fit : off + 32 ≤ 96) : WriteBlock s.mem (slot s off).base :=
  write_block _ _ (m.valid off fit)
    (fun p inSlot => m.writeLocals p (regionSlice_inside _ _ _ m.locals fit p inSlot)) (by exact Nat.le_refl _)

theorem RoundMemory.writeSlot {base : Word} {s t : State} (m : RoundMemory base s)
    (off : Nat) (fit : off + 32 ≤ 96) (words : Words) (sp : t.sp = s.sp)
    (memory : t.mem = writeLimbs s.mem (slot s off).base words) : RoundMemory base t := by
  have loc : activeScratch t = activeScratch s := by rw [activeScratch, activeScratch, sp]
  have apart : (slot s off).Disjoint (constantsRegion base) :=
    disjoint_subsets m.separate (fun p hit => regionSlice_inside _ _ _ m.locals fit p hit) (fun _ hit => hit)
  refine ⟨loc.symm ▸ m.locals, ?_, ?_, m.constants, loc.symm ▸ m.separate, ?_, ?_, ?_⟩
  · intro p hit
    rw [memory]
    exact writeWords_canRead _ _ _ _ _ _ (m.readLocals p (loc ▸ hit))
  · intro p hit
    rw [memory, writeLimbs, writeWords_canWrite]
    exact m.writeLocals p (loc ▸ hit)
  · intro p hit
    rw [memory]
    exact writeWords_canRead _ _ _ _ _ _ (m.readConstants p hit)
  · rw [memory]
    exact (write_limbs_other _ _ _ _ rfl (m.valid off fit) m.constants apart
      (by change 32 ≤ 40; decide)).trans m.modulusMatch
  · rw [memory]
    exact (write_read_other _ _ _ _ rfl (m.valid off fit) m.constants apart 32
      (by change 40 ≤ 40; decide)).trans m.inverseMatch

theorem Product.operands (p : Product) {base : Word} {s : State} (m : RoundMemory base s)
    (pc : s.pc = base + BitVec.ofNat 64 p.prepareOffset)
    (canonical : (readLimbs s.mem (right p s).base).value < modulus) :
    Crypto.Kzg.FrMul.ARM64.Operands (p.callee s) := by
  rcases p.enter s base pc with ⟨atChild, _, lhs, rhs, dest, memory, _, _⟩
  have leftBase : (left p s).base = s.sp + p.leftOffset.zeroExtend 64 := by cases p <;> rfl
  have rightBase : (right p s).base = s.sp + p.rightOffset.zeroExtend 64 := by cases p <;> rfl
  have outBase : (output p s).base = s.sp + p.outputOffset.zeroExtend 64 := by cases p <;> rfl
  rw [← leftBase] at lhs
  rw [← rightBase] at rhs
  rw [← outBase] at dest
  have consts : Crypto.Kzg.FrMul.ARM64.constantAddr (p.callee s) = (constantsRegion base).base := by
    rw [Crypto.Kzg.FrMul.ARM64.constantAddr, atChild]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memory, lhs]
    exact m.readable _ (by cases p <;> decide)
  · rw [memory, rhs]
    exact m.readable _ (by cases p <;> decide)
  · rw [memory, consts]
    exact read_block _ _ m.constants m.readConstants (by change 32 ≤ 40; decide)
  · rw [memory, consts]; exact m.modulusMatch
  · rw [memory, consts]
    exact caller_region_read _ _ m.constants m.readConstants 32 8 (by change 40 ≤ 40; decide)
  · rw [memory, consts]; exact m.inverseMatch
  · rw [memory, dest]
    exact m.writable _ (by cases p <;> decide)
  · rw [memory, rhs]; exact canonical

theorem Product.separate (p : Product) {base : Word} {s : State} (m : RoundMemory base s) :
    (output p s).Disjoint (left p s) ∧ (output p s).Disjoint (right p s) := by
  have accCopy := regionSlices_disjoint (activeScratch s) 0 32 32 32 m.locals (by decide) (by change _ ≤ 96; decide)
  have accTmp := regionSlices_disjoint (activeScratch s) 0 32 64 32 m.locals (by decide) (by change _ ≤ 96; decide)
  cases p
  · exact ⟨fun a hit => accTmp a ⟨hit.2, hit.1⟩, fun a hit => accTmp a ⟨hit.2, hit.1⟩⟩
  · exact ⟨accTmp, accCopy⟩

attribute [local irreducible] Product.result

set_option maxHeartbeats 4000000 in
theorem Product.result_memory (p : Product) {base : Word} {s : State} (m : RoundMemory base s)
    (pc : s.pc = base + BitVec.ofNat 64 p.prepareOffset)
    (canonical : (readLimbs s.mem (right p s).base).value < modulus) :
    let out := p.result s
    (∃ words, out.mem = writeLimbs s.mem (output p s).base words) ∧
      RoundMemory base out ∧
      (readLimbs out.mem (output p out).base).value =
        referenceValue (readLimbs s.mem (left p s).base).value (readLimbs s.mem (right p s).base).value := by
  obtain ⟨words, mem, value, _, _, sp, _, _⟩ := p.serial_product s base pc (p.operands m pc canonical)
  have leftBase : (left p s).base = s.sp + p.leftOffset.zeroExtend 64 := by cases p <;> rfl
  have rightBase : (right p s).base = s.sp + p.rightOffset.zeroExtend 64 := by cases p <;> rfl
  have outBase : (output p s).base = s.sp + p.outputOffset.zeroExtend 64 := by cases p <;> rfl
  rw [← leftBase, ← rightBase] at value
  rw [← outBase] at mem
  refine ⟨⟨words, mem⟩, m.writeSlot p.outputOffset.toNat (by cases p <;> decide) words sp mem, ?_⟩
  have destination : output p (p.result s) = output p s := by simp [output, slot, activeScratch, sp]
  rw [destination, mem, written_limbs, value]

end Crypto.Kzg.FrPow.ARM64
