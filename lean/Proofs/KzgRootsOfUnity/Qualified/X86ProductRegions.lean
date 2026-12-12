import Proofs.KzgRootsOfUnity.Qualified.X86ProductArgs
import Proofs.KzgRootsOfUnity.Qualified.X86Regions

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)
open Crypto.Kzg.FrMul.X86_64 (savedBase stackRegion scratchRegion resultRegion leftRegion rightRegion linkRegion)

theorem product_stack {s t : Cpu} (sp : t.regs.get .rsp = childStack s) :
    stackRegion t = regionSlice (stackArea s) 160 48 := by
  rw [stackArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨t.regs.get .rsp - 40#64, 48⟩ : Region) = ⟨s.regs.get .rsp - 168#64, 48⟩
  rw [sp, child_stack, BitVec.sub_sub]
  rfl

theorem product_scratch {s t : Cpu} (sp : t.regs.get .rsp = childStack s) :
    scratchRegion t = regionSlice (stackArea s) 160 40 := by
  have base := congrArg Region.base (product_stack sp)
  change (⟨(stackRegion t).base, 40⟩ : Region) = _
  rw [base]
  rfl

theorem product_link {s t : Cpu} (sp : t.regs.get .rsp = childStack s) :
    linkRegion t = regionSlice (stackArea s) 200 8 := by
  unfold linkRegion
  rw [sp, linkage_slice]

theorem product_region_placement {base : Val} {s v t : Cpu} {i : Nat}
    (args : ProductArgs base v t i) (stack : v.regs.get .rsp = locals s)
    (table : v.regs.get .rbx = s.regs.get .rsi) :
    t.regs.get .rsp = childStack s ∧
    resultRegion t = element (s.regs.get .rsi) i ∧
    leftRegion t = element (s.regs.get .rsi) (i - 1) ∧
    rightRegion t = regionSlice (stackArea s) 240 32 := by
  refine ⟨args.stack.trans (congrArg (· - 8#64) stack), ?_, ?_, ?_⟩
  · change (⟨t.regs.get .rdx, 32⟩ : Region) = _
    rw [args.dest, table]
    rfl
  · change (⟨t.regs.get .rdi, 32⟩ : Region) = _
    rw [args.previous, table]
    rfl
  · change (⟨t.regs.get .rsi, 32⟩ : Region) = _
    rw [args.root, stack, point_slice]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
