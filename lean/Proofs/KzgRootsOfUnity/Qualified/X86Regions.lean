import Proofs.KzgRootsOfUnity.Qualified.X86Invocation
import Proofs.KzgFrPow.X86Invocation

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice stackRegion_slice frame_base_end)

def locals (s : Cpu) : Val := s.regs.get .rsp - 120#64

def savedArea (s : Cpu) := regionSlice (stackArea s) 280 48

def childStack (s : Cpu) := locals s - 8#64

theorem child_stack (s : Cpu) : childStack s = s.regs.get .rsp - 128#64 := by
  unfold childStack locals
  rw [BitVec.sub_sub]
  rfl

theorem generator_stack_slice {s t : Cpu} (sp : t.regs.get .rsp = childStack s) :
    Crypto.Kzg.FrFromU64.X86_64.wideStack t = regionSlice (stackArea s) 64 144 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨t.regs.get .rsp - 136#64, 144⟩ : Region) = ⟨s.regs.get .rsp - 264#64, 144⟩
  rw [sp, child_stack, BitVec.sub_sub]
  rfl

theorem generator_owned_slice {s t : Cpu} (sp : t.regs.get .rsp = childStack s) :
    Crypto.Kzg.FrFromU64.X86_64.ownedStack t = regionSlice (stackArea s) 64 136 := by
  have base := congrArg Region.base (generator_stack_slice sp)
  change (⟨(Crypto.Kzg.FrFromU64.X86_64.wideStack t).base, 136⟩ : Region) = _
  rw [base]
  rfl

theorem power_stack_slice {s t : Cpu} (sp : t.regs.get .rsp = childStack s) :
    Crypto.Kzg.FrPow.X86_64.totalStack t = regionSlice (stackArea s) 0 200 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨t.regs.get .rsp - 200#64, 200⟩ : Region) = ⟨s.regs.get .rsp - 328#64, 200⟩
  rw [sp, child_stack, BitVec.sub_sub]
  rfl

theorem linkage_slice (s : Cpu) :
    (⟨childStack s, 8⟩ : Region) = regionSlice (stackArea s) 200 8 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide), child_stack]

theorem exponent_slice (s : Cpu) :
    (⟨locals s, 32⟩ : Region) = regionSlice (stackArea s) 208 32 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem point_slice (s : Cpu) :
    (⟨locals s + 32#64, 32⟩ : Region) = regionSlice (stackArea s) 240 32 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.regs.get .rsp - 120#64 + 32#64, 32⟩ : Region) = ⟨s.regs.get .rsp - 88#64, 32⟩
  rw [show (120#64 : Val) = 88#64 + 32#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem child_stack_aligned {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) :
    (childStack s).toNat % 16 = 8 := by
  rw [child_stack]
  have noWrap := frame_base_end (s.regs.get .rsp) 128 (by have := c.stackSpace; omega)
  change ((s.regs.get .rsp) - 128#64).toNat + 128 = (s.regs.get .rsp).toNat at noWrap
  have := c.align
  omega

theorem point_aligned {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) :
    (locals s + 32#64).toNat % 8 = 0 := by
  have noWrap := frame_base_end (s.regs.get .rsp) 120 (by have := c.stackSpace; omega)
  change (locals s).toNat + 120 = (s.regs.get .rsp).toNat at noWrap
  rw [BitVec.toNat_add]
  change (((locals s).toNat + 32) % 2 ^ 64) % 8 = 0
  have := c.align
  omega

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
