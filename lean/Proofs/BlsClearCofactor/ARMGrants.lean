import Proofs.BlsClearCofactor.ARMResources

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

variable {base : Word} {c : Invocation base} {s t : State} {k : Callee}
  {i j : Slot} {r : Region}

def child (s : State) (k : Callee) := stackRegion s.sp (usage k)

structure Nested (c : Invocation base) (s : State) (k : Callee) extends Stable c s where
  pc : s.pc = target base k
  live : s.status = .Running
  sp : s.sp = c.cpu.sp - 96#64
  link : (s.readReg64 .lr).toNat % 4 = 0

namespace Nested

theorem base_aligned (h : Nested c s k) : (target base k).toNat % 8 = 0 := by
  unfold target
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,c.alignedBase]
  cases k <;> decide +kernel

theorem pc_aligned (h : Nested c s k) : (target base k).toNat % 4 = 0 := by
  have a := h.base_aligned
  omega

theorem aligned (h : Nested c s k) : s.spAligned = true := by
  change ((s.sp &&& 15#64) == 0#64) = true
  rw [h.sp,c.frame_aligned];rfl

theorem available (h : Nested c s k) : usage k ≤ s.sp.toNat := by
  have ok := c.available
  have enough := within k
  rw [h.sp,BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem valid (h : Nested c s k) : (child s k).Valid :=
  Crypto.HMACSHA256.stackRegion_valid _ _ h.available

theorem area (h : Nested c s k) :
    child s k = slice (stack c.cpu) (3360 - usage k) (usage k) := by
  unfold child stack stackRegion slice
  rw [h.sp]
  congr 1
  cases k <;> simp only [usage] <;> bv_omega

theorem fits (k : Callee) (s : State) : (3360 - usage k) + usage k ≤ (stack s).bytes := by
  change _ ≤ 3456
  have := within k;omega

theorem positive (k : Callee) : 0 < usage k := by cases k <;> decide

theorem inside (h : Nested c s k) (p : Word) (hit : (child s k).Contains p) :
    (stack c.cpu).Contains p := by
  rw [h.area] at hit
  exact slice_inside _ _ _ c.stack_valid (fits k c.cpu) (positive k) p hit

theorem away (h : Nested c s k) : (child s k).Disjoint (frame c.cpu) := by
  rw [h.area,c.frame_eq]
  apply slices_disjoint _ _ _ _ _ c.stack_valid
  · have := within k;omega
  · change _ ≤ 3456;decide
  · exact positive k
  · decide

theorem apart (h : Nested c s k) (i : Slot) : (child s k).Disjoint (slot c.cpu i) :=
  fun p x => c.stackApart i p ⟨h.inside p x.1,x.2⟩

theorem publicStack (h : Nested c s k) (a : ∀ p, r.Contains p → (scopeAt base c.cpu).shared p) :
    (child s k).Disjoint r :=
  fun p u => c.separate p (.inl (h.inside p u.1)) (a p u.2)

theorem publicSlot (h : Nested c s k) (x : i ≠ .input)
    (a : ∀ p, r.Contains p → (scopeAt base c.cpu).shared p) :
    (slot c.cpu i).Disjoint r :=
  fun p u => c.separate p (.inr ⟨i,x,u.1⟩) (a p u.2)

theorem readStack (h : Nested c s k) (p : Word) (a : (child s k).Contains p) :
    s.mem.canRead p 1 = true := h.readable p 1 (c.readStack p (h.inside p a))

theorem writeStack (h : Nested c s k) (p : Word) (a : (child s k).Contains p) :
    s.mem.canWrite p 1 = true := h.writable p (.inl (h.inside p a))

theorem readSlot (h : Nested c s k) (i : Slot) (p : Word) (a : (slot c.cpu i).Contains p) :
    s.mem.canRead p 1 = true := h.readable p 1 (c.reads i p a)

theorem writeSlot (h : Nested c s k) (x : i ≠ .input) (p : Word) (a : (slot c.cpu i).Contains p) :
    s.mem.canWrite p 1 = true := h.writable p (.inr ⟨i,x,a⟩)

theorem readPool (h : Nested c s k) (p : Word) (a : constants base p) :
    s.mem.canRead p 1 = true := h.readable p 1 (c.pools p a)

end Nested

theorem return_aligned (c : Invocation base) (n : Site) : (atIndex base (n.val+1)).toNat % 4 = 0 := by
  have base4 : base.toNat % 4 = 0 := by have := c.alignedBase;omega
  have off : ∀ i : Site, (BitVec.ofNat 64 (startOffset (i.val+1))).toNat % 4 = 0 := by decide +kernel
  unfold atIndex
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,base4,off]

#print axioms Nested.area
#print axioms return_aligned
end Crypto.BlsClearCofactor.ARM64
