import Proofs.KzgRootsOfUnity.RISCVInvocation

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice frame_base_end stackRegion_aligned)

def locals (s : CPU) : Addr := s.reg 2#5 - 176#64

theorem power_stack_slice (s : CPU) :
    stackRegion (locals s) 256 = regionSlice (stackArea s) 0 256 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 176#64 - 256#64, 256⟩ : Region) = ⟨s.reg 2#5 - 432#64, 256⟩
  rw [BitVec.sub_sub]
  rfl

theorem generator_stack_slice (s : CPU) :
    stackRegion (locals s) 224 = regionSlice (stackArea s) 32 224 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 176#64 - 224#64, 224⟩ : Region) = ⟨s.reg 2#5 - 400#64, 224⟩
  rw [BitVec.sub_sub]
  rfl

theorem exponent_slice (s : CPU) :
    (⟨locals s, 32⟩ : Region) = regionSlice (stackArea s) 256 32 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem point_slice (s : CPU) :
    (⟨locals s + 32#64, 32⟩ : Region) = regionSlice (stackArea s) 288 32 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 176#64 + 32#64, 32⟩ : Region) = ⟨s.reg 2#5 - 144#64, 32⟩
  rw [show (176#64 : Addr) = 144#64 + 32#64 by rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem locals_aligned {base : Addr} {s : CPU} {order : Nat} (call : Invocation base s order) :
    (locals s).toNat % 16 = 0 := by
  exact stackRegion_aligned (s.reg 2#5) 176 call.stackAlign (by decide) (by have := call.stackSize; omega)

theorem locals_available {base : Addr} {s : CPU} {order : Nat} (call : Invocation base s order) :
    256 ≤ (locals s).toNat := by
  have reserved := call.stackSize
  have noWrap := frame_base_end (s.reg 2#5) 176 (by omega)
  change (locals s).toNat + 176 = (s.reg 2#5).toNat at noWrap
  omega

end Crypto.Kzg.RootsOfUnity.RISCV64
