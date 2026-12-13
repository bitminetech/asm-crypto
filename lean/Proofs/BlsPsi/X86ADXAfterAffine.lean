import Proofs.BlsPsi.X86ADXThroughAffine

namespace Crypto.BlsPsi.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem affine_preserves {base : Val} {c : Invocation base} {s : Cpu}
    (r : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s)
    (p : Val) (frame : ¬(affineFrame c.cpu).Contains p) (out : ¬(affineScratch c.cpu).Contains p) :
    s.mem.read p = (affineCPU base c.cpu).mem.read p := by
  have e := affine_entry c
  have g := affine_geometry e
  exact r.frame p (g.frame ▸ frame) (g.output ▸ out)

theorem affine_child_keeps_code {base : Val} {c : Invocation base} {s : Cpu}
    (r : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :
    ∀ i : Image, loaded i.bytes (i.address c.cpu base) s := by
  have before := affine_entry c
  intro i off limit
  let p := i.address c.cpu base+BitVec.ofNat 64 off
  have code : codeMember base c.cpu p :=
    ⟨i,caller_region_contains_offset (i.extent c.cpu base) (c.valid i) off limit⟩
  have safe (src : Region) (inside : ∀ q, src.Contains q → (frame c.cpu).Contains q) :
      ¬src.Contains p := fun h => c.separated p (.inr (inside p h)) (.inl code)
  have stored := affine_preserves (c := c) r p (safe _ (affine_spill_inside c)) (safe _ (scratch_inside c))
  exact (congrArg UInt8.ofBitVec stored).trans (before.loaded i off limit)

private theorem saved_rbx (s t : Cpu) (kept : ∀ i : Fin 6,
    t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) :
    t.regs.get .rbx = s.regs.get .rbx := kept 0

private theorem saved_rbp (s t : Cpu) (kept : ∀ i : Fin 6,
    t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) :
    t.regs.get .rbp = s.regs.get .rbp := kept 1

private theorem saved_r13 (s t : Cpu) (kept : ∀ i : Fin 6,
    t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) :
    t.regs.get .r13 = s.regs.get .r13 := kept 3

structure AffineReturned {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base+142#64
  sp : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64
  point : s.regs.get .rbp = c.cpu.regs.get .rdi
  result : s.regs.get .rbx = c.cpu.regs.get .rsi
  mask : s.regs.get .r13 = (affineCPU base c.cpu).regs.get .r13
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s
  live : s.ms = none

theorem affine_returned {base : Val} {c : Invocation base} {s : Cpu}
    (r : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) : AffineReturned c s := by
  have e := affine_entry c
  refine ⟨r.returns.trans e.link,?_,(saved_rbp _ _ r.saved).trans e.point,(saved_rbx _ _ r.saved).trans e.result,
    saved_r13 _ _ r.saved,affine_child_keeps_code r,r.live⟩
  have sp : s.regs.get .rsp = (affineCPU base c.cpu).regs.get .rsp+8#64 := r.stack
  rw [sp,e.stack,callSlot_start,BitVec.sub_add_cancel]

end Crypto.BlsPsi.X86_64.ADX
