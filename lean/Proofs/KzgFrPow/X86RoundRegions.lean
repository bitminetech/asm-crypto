import Proofs.KzgFrPow.X86ProductMemory

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint regionSlice_inside)
open Crypto.Kzg.FrMul.X86_64 (leftRegion rightRegion resultRegion scratchRegion stackRegion poolRegion savedBase)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrMul (pack negInverse)

def roundStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 48#64, 144⟩
def localAccumulator (s : Cpu) : Region := regionSlice (roundStack s) 48 32
def localCopy (s : Cpu) : Region := regionSlice (roundStack s) 80 32
def localTemporary (s : Cpu) : Region := regionSlice (roundStack s) 112 32
def productStack (s : Cpu) : Region := regionSlice (roundStack s) 0 48
def productScratch (s : Cpu) : Region := regionSlice (roundStack s) 0 40

def localRight (site : ProductSite) (s : Cpu) : Region :=
  match site with
  | .square => localAccumulator s
  | .multiply => localCopy s

def localLeft (site : ProductSite) (s : Cpu) : Region :=
  match site with
  | .square => localAccumulator s
  | .multiply => localTemporary s

def localOutput (site : ProductSite) (s : Cpu) : Region :=
  match site with
  | .square => localTemporary s
  | .multiply => localAccumulator s

theorem temp_address (s : Cpu) : (localTemporary s).base = s.regs.get .rsp + 64#64 := by
  change s.regs.get .rsp - 48#64 + 112#64 = _
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

theorem local_acc_address (s : Cpu) : (localAccumulator s).base = s.regs.get .rsp := by
  change s.regs.get .rsp - 48#64 + 48#64 = _
  exact BitVec.sub_add_cancel _ _

theorem local_copy_address (s : Cpu) : (localCopy s).base = copyAddress s := by
  unfold localCopy roundStack regionSlice copyAddress
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem local_link (s : Cpu) : callLink s = regionSlice (roundStack s) 40 8 := by
  unfold callLink regionSlice roundStack
  congr 1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

structure ProductRegions (site : ProductSite) (base : Val) (s : Cpu) : Prop where
  left : leftRegion (site.callee s) = localLeft site s
  right : rightRegion (site.callee s) = localRight site s
  out : resultRegion (site.callee s) = localOutput site s
  stack : stackRegion (site.callee s) = productStack s
  scratch : scratchRegion (site.callee s) = productScratch s

theorem ProductSite.regions (site : ProductSite) {base : Val} {s : Cpu}
    (entered : ProductEntry site base s) : ProductRegions site base s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold leftRegion
    rw [entered.left]
    cases site
    · change (⟨s.regs.get .rsp + 0#64, 32⟩ : Region) = localAccumulator s
      rw [BitVec.add_zero, ← local_acc_address s]; rfl
    · change (⟨s.regs.get .rsp + 64#64, 32⟩ : Region) = localTemporary s
      rw [← temp_address s]; rfl
  · have read := entered.right
    unfold rightRegion
    rw [read]
    cases site
    · change (⟨s.regs.get .rsp + 0#64, 32⟩ : Region) = localAccumulator s
      rw [BitVec.add_zero]
      exact congrArg (fun p => (⟨p, 32⟩ : Region)) (local_acc_address s).symm
    · exact congrArg (fun p => (⟨p, 32⟩ : Region)) (local_copy_address s).symm
  · unfold resultRegion
    rw [entered.destination]
    cases site
    · change (⟨s.regs.get .rsp + 64#64, 32⟩ : Region) = localTemporary s
      rw [← temp_address s]; rfl
    · change (⟨s.regs.get .rsp + 0#64, 32⟩ : Region) = localAccumulator s
      rw [BitVec.add_zero, ← local_acc_address s]; rfl
  · unfold stackRegion productStack regionSlice roundStack savedBase
    rw [entered.stack, BitVec.sub_sub, BitVec.add_zero]
    rfl
  · unfold scratchRegion productScratch regionSlice roundStack savedBase
    rw [entered.stack, BitVec.sub_sub, BitVec.add_zero]
    rfl

structure RoundMemory (base : Val) (authority : Authority) (s : Cpu) : Prop where
  span : (roundStack s).Valid
  scratchRead : ∀ p, (roundStack s).Contains p → canonical p = true ∧ authority.readable p
  scratchWrite : ∀ p, (roundStack s).Contains p → canonical p = true ∧ authority.writable p
  pool : (poolRegion (multiplyAddress base)).Valid
  poolSeparate : (roundStack s).Disjoint (poolRegion (multiplyAddress base))
  poolRead : ∀ p, (poolRegion (multiplyAddress base)).Contains p → canonical p = true ∧ authority.readable p
  modulusMatch : pack (Crypto.Kzg.FrMul.X86_64.correctionConstants s (multiplyAddress base)) = modulus
  inverseMatch : Crypto.Kzg.FrMul.X86_64.constantWord s (multiplyAddress base) 32 = BitVec.ofNat 64 negInverse
  accumulatorCanonical : (readLimbs s.mem (accumulator s)).value < modulus
  copyCanonical : (readLimbs s.mem (copyAddress s)).value < modulus

end Crypto.Kzg.FrPow.X86_64
