import Proofs.KzgRootsOfUnity.Qualified.RISCVInvocation

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice frame_base_end stackRegion_aligned)

def locals (s : CPU) : Addr := s.reg 2#5 - 192#64

def savedArea (s : CPU) : Region := regionSlice (stackArea s) 368 104

theorem power_stack_slice (s : CPU) :
    stackRegion (locals s) 288 = regionSlice (stackArea s) 0 288 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 192#64 - 288#64, 288⟩ : Region) = ⟨s.reg 2#5 - 480#64, 288⟩
  rw [BitVec.sub_sub]
  rfl

theorem generator_stack_slice (s : CPU) :
    stackRegion (locals s) 224 = regionSlice (stackArea s) 64 224 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 192#64 - 224#64, 224⟩ : Region) = ⟨s.reg 2#5 - 416#64, 224⟩
  rw [BitVec.sub_sub]
  rfl

theorem exponent_slice (s : CPU) :
    (⟨locals s, 32⟩ : Region) = regionSlice (stackArea s) 288 32 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem point_slice (s : CPU) :
    (⟨locals s + 32#64, 32⟩ : Region) = regionSlice (stackArea s) 320 32 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 192#64 + 32#64, 32⟩ : Region) = ⟨s.reg 2#5 - 160#64, 32⟩
  rw [show (192#64 : Addr) = 160#64 + 32#64 by rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem locals_aligned {base : Addr} {s : CPU} {order : Nat} (call : Invocation base s order) :
    (locals s).toNat % 16 = 0 := by
  exact stackRegion_aligned (s.reg 2#5) 192 call.stackAlign (by decide) (by have := call.stackSize; omega)

theorem locals_available {base : Addr} {s : CPU} {order : Nat} (call : Invocation base s order) :
    288 ≤ (locals s).toNat := by
  have reserved := call.stackSize
  have noWrap := frame_base_end (s.reg 2#5) 192 (by omega)
  change (locals s).toNat + 192 = (s.reg 2#5).toNat at noWrap
  omega

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
