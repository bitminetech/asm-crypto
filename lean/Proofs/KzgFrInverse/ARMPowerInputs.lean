import Proofs.KzgFrInverse.ARMRegions
import Proofs.KzgFrInverse.ARMFinish

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
  (frameMem savedRegister writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)

def localArea (s : State) : Region := ⟨powerLocals s, 160⟩
def localAcc (s : State) : Region := subregion (localArea s) 0 32
def localCopy (s : State) : Region := subregion (localArea s) 32 32
def localSave (s : State) : Region := subregion (localArea s) 64 96

def sourceArea (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def outputArea (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def literalOne (s : State) : Region := ⟨oneAddress s.pc, 32⟩
def literalExponent (s : State) : Region := ⟨s.readReg64 .x2, 32⟩

theorem local_acc_base (s : State) : (localAcc s).base = powerLocals s := by
  change powerLocals s + 0#64 = powerLocals s
  exact BitVec.add_zero _
theorem local_copy_base (s : State) : (localCopy s).base = powerLocals s + 32#64 := rfl
theorem local_save_base (s : State) : (localSave s).base = s.sp - 96#64 := by
  change s.sp - 160#64 + 64#64 = s.sp - 96#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

structure PowerInputs (base : Word) (s : State) (e : ExponentWords := inverseWords) : Prop where
  live : s.status = .Running
  pc : s.pc = powerBase base
  power : (imageAt base .power).CodeLoaded s.mem
  multiply : (imageAt base .product).CodeLoaded s.mem
  aligned : s.spAligned = true
  savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  stack : (localArea s).Valid
  source : (sourceArea s).Valid
  output : (outputArea s).Valid
  one : (literalOne s).Valid
  exponent : (literalExponent s).Valid
  pool : (poolRegion base).Valid
  stackSource : (localArea s).Disjoint (sourceArea s)
  stackOutput : (localArea s).Disjoint (outputArea s)
  stackOne : (localArea s).Disjoint (literalOne s)
  stackExponent : (localArea s).Disjoint (literalExponent s)
  stackModulus : (localArea s).Disjoint (poolRegion base)
  stackWrite : ∀ p, (localArea s).Contains p → s.mem.canWrite p 1 = true
  stackRead : ∀ p, (localArea s).Contains p → s.mem.canRead p 1 = true
  sourceRead : ∀ p, (sourceArea s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputArea s).Contains p → s.mem.canWrite p 1 = true
  oneRead : ∀ p, (literalOne s).Contains p → s.mem.canRead p 1 = true
  exponentRead : ∀ p, (literalExponent s).Contains p → s.mem.canRead p 1 = true
  modulusRead : ∀ p, (poolRegion base).Contains p → s.mem.canRead p 1 = true
  oneMatch : readLimbs s.mem (literalOne s).base = oneWords
  exponentMatch : ∀ i, i < 4 →
    s.mem.read64 ((literalExponent s).base + BitVec.ofNat 64 (8 * i)) = e.word i
  modulusMatch : readLimbs s.mem (poolRegion base).base = modulusWords
  inverseMatch : s.mem.read64 ((poolRegion base).base + 32#64) = BitVec.ofNat 64 negInverse
  canonical : (readLimbs s.mem (sourceArea s).base).value < modulus

theorem PowerInputs.acc_valid {base : Word} {s : State} {e : ExponentWords} (args : PowerInputs base s e) : (localAcc s).Valid :=
  subregion_valid args.stack (by change 32 ≤ 160; decide)

theorem PowerInputs.copy_valid {base : Word} {s : State} {e : ExponentWords} (args : PowerInputs base s e) : (localCopy s).Valid :=
  subregion_valid args.stack (by change 64 ≤ 160; decide)

theorem PowerInputs.saved_valid {base : Word} {s : State} {e : ExponentWords} (args : PowerInputs base s e) : (localSave s).Valid :=
  subregion_valid args.stack (by change 160 ≤ 160; decide)

theorem PowerInputs.disjoint {base : Word} {s : State} {e : ExponentWords} (args : PowerInputs base s e) {r : Region}
    (separate : (localArea s).Disjoint r) (off width : Nat) (bound : off + width ≤ 160) :
    (subregion (localArea s) off width).Disjoint r := by
  intro p h
  exact separate p ⟨subregion_member args.stack bound h.1, h.2⟩

theorem PowerInputs.frame_grants {base : Word} {s : State} {e : ExponentWords} (args : PowerInputs base s e) : SaveGrants s := by
  refine ⟨args.aligned, args.savedAligned, ?_⟩
  intro i
  rw [← local_save_base]
  exact caller_region_write _ _ args.saved_valid (fun p h =>
    args.stackWrite p (subregion_member args.stack (by change 160 ≤ 160; decide) h)) _ _
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem PowerInputs.local_read {base : Word} {s : State} {e : ExponentWords} (args : PowerInputs base s e) (off : Nat)
    (fits : off + 32 ≤ 160) : ReadBlock s.mem (subregion (localArea s) off 32).base := by
  apply read_block _ _ (subregion_valid args.stack fits) _ (by change 32 ≤ 32; decide)
  intro p h
  exact args.stackRead p (subregion_member args.stack fits h)

theorem PowerInputs.local_write {base : Word} {s : State} {e : ExponentWords} (args : PowerInputs base s e) (off : Nat)
    (fits : off + 32 ≤ 160) : WriteBlock s.mem (subregion (localArea s) off 32).base := by
  apply write_block _ _ (subregion_valid args.stack fits) _ (by change 32 ≤ 32; decide)
  intro p h
  exact args.stackWrite p (subregion_member args.stack fits h)

end Crypto.Kzg.FrInverse.ARM64
