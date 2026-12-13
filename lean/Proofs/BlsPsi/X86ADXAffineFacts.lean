import Proofs.BlsPsi.X86ADXAffineEntry
import Proofs.BlsPsi2.ZeroMemory

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read byteView_read64 read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_outside savedBase store64_outside)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_outside_delta)

open Crypto.BlsPsi2 (xyArea finiteMask)
open Crypto.BlsPsi2.X86_64 (reduce)

def affineScratch (s : Cpu) : Region := Crypto.HMACSHA256.regionSlice (frame s) 1520 192

theorem affine_scratch_shape (s : Cpu) : affineScratch s = xyArea (s.regs.get .rsp-344#64) := by
  unfold affineScratch frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

structure AffineEntry {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = Child.affine.base base
  live : s.ms = none
  input : s.regs.get .rdi = (pointArea c.cpu).base
  output : s.regs.get .rsi = (affineScratch c.cpu).base
  stack : s.regs.get .rsp = (callSlot c.cpu).base
  link : s.mem.readSize .q (s.regs.get .rsp) = base+142#64
  point : s.regs.get .rbp = c.cpu.regs.get .rdi
  result : s.regs.get .rbx = c.cpu.regs.get .rsi
  mask : s.regs.get .r13 = finiteMask (reduce (capturedCPU c.cpu) 12 != 0)
  loaded : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s
  outsideCall : ∀ p, ¬(callSlot c.cpu).Contains p → s.mem.read p = (capturedCPU c.cpu).mem.read p
  unchanged : ∀ p, ¬(frame c.cpu).Contains p → s.mem.read p = c.cpu.mem.read p

private theorem saveBase (s : Cpu) : (saved s).base = savedBase s := by
  change s.regs.get .rsp-1864#64+1816#64 = s.regs.get .rsp-48#64
  bv_omega

theorem capture_outside {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(frame c.cpu).Contains p) :
    (capturedCPU c.cpu).mem.read p = c.cpu.mem.read p := by
  have valid : (saved c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1816+48 ≤ 1864; decide)
  have no : ¬(saved c.cpu).Contains p :=
    fun held => outside (regionSlice_inside _ _ _ (frame_valid c) (by change 1816+48 ≤ 1864; decide) p held)
  have apart := caller_outside_delta _ valid p no
  rw [saveBase] at apart
  have saved : (capturedCPU c.cpu).mem = pushedMemory c.cpu 6 := (capture_effect c.cpu c.live).memory
  have before := frame_saved_outside .entry c.cpu p apart
  rw [frame_saved_memory] at before
  exact (congrArg (fun m : Mem => m.read p) saved).trans before

set_option maxRecDepth 16000 in
theorem affine_entry {base : Val} (c : Invocation base) : AffineEntry c (affineCPU base c.cpu) := by
  let s := affineReady c.cpu
  have head := mask_head c.cpu c.live
  have args := affine_arguments (maskedCPU c.cpu) head.live
  have point := args.2.1.trans head.point
  have sp := args.1.stack.trans head.stack
  have writable : (callSlot c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1512+8 ≤ 1864; decide)
  have slot : s.regs.get .rsp-8#64 = (callSlot c.cpu).base := by
    change (affineReady c.cpu).regs.get .rsp-8#64 = _
    rw [show (affineReady c.cpu).regs.get .rsp = _ from sp,callSlot_start]
  have outsideCall (p : Val) (no : ¬(callSlot c.cpu).Contains p) :
      (affineCPU base c.cpu).mem.read p = (capturedCPU c.cpu).mem.read p := by
    have apart := caller_outside_delta _ writable p no
    rw [← slot] at apart
    change (s.mem.writeSize .q (s.regs.get .rsp-8#64) (Child.affine.resume base)).read p = _
    have h : s.mem = (capturedCPU c.cpu).mem := args.1.mem.trans head.mem
    exact (store64_outside _ _ _ _ apart).trans (congrArg (fun m : Mem => m.read p) h)
  refine ⟨rfl,args.1.live,?_,?_,?_,?_,?_,?_,?_,?_,outsideCall,?_⟩
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans point
  · rw [affine_scratch_shape]
    exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans (args.2.2.trans head.stack)
  · exact (Regs.get_set_same s.regs .rsp (s.regs.get .rsp-8#64)).trans slot
  · change (s.mem.writeSize .q (s.regs.get .rsp-8#64) (Child.affine.resume base)).readSize .q
      ((s.regs.set .rsp (s.regs.get .rsp-8#64)).get .rsp) = _
    rw [Regs.get_set_same,read64_write64]
    rfl
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbp)).trans (args.1.point.trans head.point)
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)).trans (args.1.result.trans head.result)
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r13)).trans (args.1.mask.trans head.mask)
  · intro i
    exact (through_affine_setup c).keeps_code (c.rights i) (c.loaded i)
  · intro p outside
    have no : ¬(callSlot c.cpu).Contains p :=
      fun h => outside (regionSlice_inside _ _ _ (frame_valid c) (by change 1512+8 ≤ 1864; decide) p h)
    exact (outsideCall p no).trans (capture_outside c p outside)

end Crypto.BlsPsi.X86_64.ADX
