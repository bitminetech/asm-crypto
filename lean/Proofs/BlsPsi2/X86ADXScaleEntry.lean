import Proofs.BlsPsi2.X86ADXAfterAffine
import Proofs.BlsFp2MulFp.X86Complete

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXScaleEntry : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)

def scaleReady (s : Cpu) := execute scaleArgs s
def scaleCPU (base : Val) (s : Cpu) := Child.scale.enter base (scaleReady s)
def scaleTrace (s : Cpu) : List Event :=
  localTrace scaleArgs s ++ [(s.rip+18#64,Child.scale.call,[⟨true,s.regs.get .rsp-8#64,8⟩])]

structure ScaleEntry {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = Child.scale.base base
  live : t.ms = none
  source : t.regs.get .rdi = (scratch c.cpu).base
  destination : t.regs.get .rdx = (temporary (pointArea c.cpu).base).base
  scalar : t.regs.get .rsi = (scalarArea base).base
  rsp : t.regs.get .rsp = (callSlot c.cpu).base
  link : t.mem.readSize .q (t.regs.get .rsp) = base+161#64
  point : t.regs.get .rbx = c.cpu.regs.get .rdi
  mask : t.regs.get .r12 = (affineCPU base c.cpu).regs.get .r12
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) t
  outside : ∀ p, ¬(callSlot c.cpu).Contains p → t.mem.read p = s.mem.read p

set_option maxRecDepth 14000 in
theorem scale_setup {base : Val} {c : Invocation base} {s : Cpu}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s) :
    LinkedReplay (wrapper base) c.authority s (scaleTrace s) (scaleCPU base s) ∧
      ScaleEntry c s (scaleCPU base s) := by
  have current := affine_returned prior
  have facts := scale_arguments s current.live
  let prepared := scaleReady s
  have mem : prepared.mem = s.mem := facts.1.mem
  have site : prepared.rip = s.rip+18#64 := facts.1.pc
  have sp : prepared.regs.get .rsp = s.regs.get .rsp := facts.1.stack
  have slot : prepared.regs.get .rsp-8#64 = (callSlot c.cpu).base := by rw [sp,current.sp,callSlot_start]
  have perms : DataGrants c.authority scaleArgs s := ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have args := walk_local scale_args_code scale_straight current.pc (current.code .wrapper)
    (c.rights .wrapper) perms facts.1.live
  have atPC : prepared.rip = base+BitVec.ofNat 64 Child.scale.site := by rw [site,current.pc,BitVec.add_assoc]; rfl
  have grant (p : Val) (held : DataByte ⟨true,prepared.regs.get .rsp-8#64,8⟩ p) :
      canonical p = true ∧ c.authority.writable p := by
    rw [sp,current.sp] at held
    exact stack_slot_write c p held
  have called := child_replay .scale atPC facts.1.live
    (args.keeps_code (c.rights .wrapper) (current.code .wrapper)) (c.rights .wrapper) (c.targets .scale) grant
  rw [site,sp] at called
  have whole : LinkedReplay (wrapper base) c.authority s (scaleTrace s) (scaleCPU base s) := args.append called
  refine ⟨whole,⟨rfl,facts.1.live,?_,?_,?_,?_,?_,?_,?_,fun i => whole.keeps_code (c.rights i) (current.code i),?_⟩⟩
  · rw [scratch_shape]
    exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans (facts.2.2.1.trans current.sp)
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)).trans
      (facts.2.1.trans (by rw [current.point]; rfl))
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans (facts.2.2.2.trans (by
      rw [current.pc,BitVec.add_assoc]
      rfl))
  · exact (Regs.get_set_same prepared.regs .rsp (prepared.regs.get .rsp-8#64)).trans slot
  · change (prepared.mem.writeSize .q (prepared.regs.get .rsp-8#64) (Child.scale.resume base)).readSize .q
      ((prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rsp) = _
    rw [Regs.get_set_same,read64_write64]
    rfl
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)).trans (facts.1.point.trans current.point)
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r12)).trans (facts.1.mask.trans current.mask)
  · intro p outside
    have valid : (callSlot c.cpu).Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ (frame_valid c)
      (by change 1512+8 ≤ 1768; decide)
    have apart := Crypto.ARM64.Imported.caller_outside_delta _ valid p outside
    rw [← slot] at apart
    exact (Crypto.HMACSHA256.X86_64.store64_outside prepared.mem _ _ p apart).trans
      (congrArg (fun m : Mem => m.read p) mem)

end Crypto.BlsPsi2.X86_64.ADX
