import Proofs.BlsClearCofactor.X86Resources

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsClearCofactor.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

variable {c d : Resources base} {i j : Slot} {r : Region} {n : Site}

theorem saved_eq (s : Cpu) : entrySaved s = slice (stack s) 3176 48 := by
  change Region.mk (s.regs.get .rsp - 48#64) 48 = Region.mk (s.regs.get .rsp - 3224#64 + 3176#64) 48
  congr 1
  bv_omega

theorem link_base (s : Cpu) : (childLink s).base = activeStack s - 8#64 := by
  change s.regs.get .rsp - 3224#64 + 3160#64 = s.regs.get .rsp - 56#64 - 8#64
  bv_omega

namespace Resources
variable (d : Resources base)

theorem saved_valid : (entrySaved d.cpu).Valid := by
  rw [saved_eq]
  exact slice_valid _ _ _ (d.stack_valid) (by change _ ≤ 3224;decide) (by decide)

theorem saved_inside (p : Val) (hit : (entrySaved d.cpu).Contains p) : (stack d.cpu).Contains p := by
  rw [saved_eq] at hit
  exact slice_inside _ 3176 48 (d.stack_valid) (by change _ ≤ 3224;decide) (by decide) p hit

theorem link_valid : (childLink d.cpu).Valid :=
  slice_valid _ 3160 8 (d.stack_valid) (by change _ ≤ 3224;decide) (by decide)

theorem link_inside (p : Val) (hit : (childLink d.cpu).Contains p) : (stack d.cpu).Contains p :=
  slice_inside _ 3160 8 (d.stack_valid) (by change _ ≤ 3224;decide) (by decide) p hit

theorem link_saved : (childLink d.cpu).Disjoint (entrySaved d.cpu) := by
  rw [saved_eq]
  exact slices_disjoint _ 3160 8 3176 48 (d.stack_valid) (by decide)
    (by change _ ≤ 3224;decide) (by decide) (by decide)

theorem active_aligned : (activeStack d.cpu).toNat % 16 = 0 := by
  have h := d.aligned
  unfold activeStack
  rw [BitVec.toNat_sub]
  change ((2^64 - 56 + (d.cpu.regs.get .rsp).toNat) % 2^64) % 16 = 0
  omega

end Resources

theorem within (k : Callee) : usage k ≤ 3160 := by cases k <;> decide

theorem reverse {x y : Region} (h : x.Disjoint y) : y.Disjoint x := fun p u => h p u.symm

structure Nested (c : Resources base) (s : Cpu) (k : Callee) extends Stable c s where
  pc : s.rip = target base k
  sp : s.regs.get .rsp = (childLink c.cpu).base
  canonicalLink : canonical (link s) = true

namespace Nested

theorem aligned (h : Nested c s k) : (s.regs.get .rsp).toNat % 16 = 8 := by
  have := c.aligned
  rw [h.sp,link_base,activeStack,BitVec.toNat_sub,BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem shared (h : Nested c s k) (p : Val) (hit : cofactorStatic (target base k) s p k) :
    (scopeAt base c.cpu).shared p := .inr (.inl ⟨k,s,h.pc,hit⟩)

theorem tables (h : Nested c s k) : Tables (target base k) s c.authority k :=
  c.tables k s h.pc (fun p a => h.outside p (fun e => c.separate p e (h.shared p a)))

theorem incoming (h : Nested c s k) : entryLink s = childLink c.cpu := by
  change Region.mk (s.regs.get .rsp) 8 = Region.mk (childLink c.cpu).base 8
  rw [h.sp]

theorem available (h : Nested c s k) : usage k ≤ (s.regs.get .rsp).toNat := by
  have := c.available
  have := within k
  rw [h.sp,link_base,activeStack,BitVec.toNat_sub,BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem valid (h : Nested c s k) : (child s k).Valid :=
  stackRegion_valid _ _ h.available

theorem area (h : Nested c s k) :
    child s k = slice (stack c.cpu) (3160 - usage k) (usage k) := by
  unfold child stack stackRegion slice
  rw [h.sp,link_base,activeStack]
  congr 1
  cases k <;> simp only [usage] <;> bv_omega

theorem fits (k : Callee) (s : Cpu) : (3160 - usage k) + usage k ≤ (stack s).bytes := by
  change _ ≤ 3224
  have := within k;omega

theorem positive (k : Callee) : 0 < usage k := by cases k <;> decide

theorem inside (h : Nested c s k) (p : Val) (hit : (child s k).Contains p) :
    (stack c.cpu).Contains p := by
  rw [h.area] at hit
  exact slice_inside _ _ _ c.stack_valid (fits k c.cpu) (positive k) p hit

theorem away (h : Nested c s k) : (child s k).Disjoint (entrySaved c.cpu) := by
  rw [h.area,saved_eq]
  apply slices_disjoint _ _ _ _ _ c.stack_valid
  · have := within k;omega
  · change _ ≤ 3224;decide
  · exact positive k
  · decide

theorem apart (h : Nested c s k) (i : Slot) : (child s k).Disjoint (slot c.cpu i) :=
  fun p x => c.stackApart i p ⟨h.inside p x.1,x.2⟩

theorem linkValid (h : Nested c s k) : (entryLink s).Valid := by
  rw [h.incoming];exact c.link_valid

theorem linkInside (h : Nested c s k) (p : Val) (a : (entryLink s).Contains p) :
    (stack c.cpu).Contains p := by rw [h.incoming] at a;exact c.link_inside p a

theorem linkStack (h : Nested c s k) : (child s k).Disjoint (entryLink s) := by
  rw [h.area,h.incoming]
  apply slices_disjoint _ _ _ _ _ c.stack_valid
  · have := within k;omega
  · change _ ≤ 3224;decide
  · exact positive k
  · decide

theorem slotLink (h : Nested c s k) (i : Slot) : (slot c.cpu i).Disjoint (entryLink s) :=
  fun p a => c.stackApart i p ⟨h.linkInside p a.2,a.1⟩

theorem publicStack (h : Nested c s k) (a : ∀ p, r.Contains p → (scopeAt base c.cpu).shared p) :
    (child s k).Disjoint r :=
  fun p u => c.separate p (.inl (h.inside p u.1)) (a p u.2)

theorem publicSlot (h : Nested c s k) (x : i ≠ .input)
    (a : ∀ p, r.Contains p → (scopeAt base c.cpu).shared p) :
    (slot c.cpu i).Disjoint r :=
  fun p u => c.separate p (.inr ⟨i,x,u.1⟩) (a p u.2)

theorem readStack (h : Nested c s k) : CanRead (child s k) c.authority :=
  fun p a => c.readStack p (h.inside p a)

theorem writeStack (h : Nested c s k) : CanWrite (child s k) c.authority :=
  fun p a => c.writes p (.inl (h.inside p a))

theorem writeSlot (h : Nested c s k) (x : i ≠ .input) : CanWrite (slot c.cpu i) c.authority :=
  fun p a => c.writes p (.inr ⟨i,x,a⟩)

theorem readLink (h : Nested c s k) : CanRead (entryLink s) c.authority :=
  fun p a => c.readStack p (h.linkInside p a)

end Nested

#print axioms Nested.area
end Crypto.BlsClearCofactor.X86_64
