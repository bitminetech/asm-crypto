import Proofs.BlsPsi2.X86ADXSelectStage
import Proofs.BlsFp2NegStandard.X86Run

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXNegEntry : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)

theorem x_select_ready {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (prior : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) s)
    (path : ScalePath (scaleCall prior) events t)
    (result : ScaleResult (scaleCall prior) t) : BeforeSelect c false t := by
  have state := scale_returned prior path result
  have scanned := affine_entry c
  exact ⟨state.pc,state.point,state.rsp,state.mask.trans (scanned.mask.trans (congrArg finiteMask (finite_scan c))),
    state.live,state.code⟩

def negReady (s : Cpu) := execute negArgs s
def negateCPU (base : Val) (s : Cpu) := Child.negate.enter base (negReady s)
def negateTrace (s : Cpu) : List Event :=
  localTrace negArgs s ++ [(s.rip+12#64,Child.negate.call,[⟨true,s.regs.get .rsp-8#64,8⟩])]

structure NegEntry {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = Child.negate.base base
  live : t.ms = none
  src : t.regs.get .rdi = (affineArea (scratch c.cpu).base 1).base
  dst : t.regs.get .rsi = (temporary (pointArea c.cpu).base).base
  stack : t.regs.get .rsp = (callSlot c.cpu).base
  link : t.mem.readSize .q (t.regs.get .rsp) = base+223#64
  point : t.regs.get .rbx = c.cpu.regs.get .rdi
  mask : t.regs.get .r12 = finiteMask (finite c.cpu)
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) t
  outside : ∀ p, ¬(callSlot c.cpu).Contains p → t.mem.read p = s.mem.read p

set_option maxRecDepth 15000 in
theorem neg_setup {base : Val} {c : Invocation base} {s : Cpu} (ready : BeforeSelect c false s) :
    LinkedReplay (wrapper base) c.authority (selectedCPU false s) (negateTrace (selectedCPU false s))
      (negateCPU base (selectedCPU false s)) ∧
    NegEntry c (selectedCPU false s) (negateCPU base (selectedCPU false s)) := by
  let mid := selectedCPU false s
  let prepared := negReady mid
  have selectStart := select_entry ready
  obtain ⟨selected,result⟩ := select_stage ready
  have pc : mid.rip = base+206#64 := result.pc.trans (by rw [if_pos rfl,selectStart.pc,BitVec.add_assoc]; rfl)
  have sp := result.stack.trans selectStart.stack
  have point := result.point.trans selectStart.point
  have mask := result.mask.trans selectStart.mask
  have facts := neg_arguments mid result.live
  have atPC : prepared.rip = base+BitVec.ofNat 64 Child.negate.site :=
    facts.1.pc.trans (by rw [pc,BitVec.add_assoc]; rfl)
  have exactSP : prepared.regs.get .rsp = mid.regs.get .rsp := facts.1.stack
  have slot : prepared.regs.get .rsp-8#64 = (callSlot c.cpu).base := by
    rw [exactSP,sp,callSlot_start]
  have grants (p : Val) (inside : DataByte ⟨true,prepared.regs.get .rsp-8#64,8⟩ p) :
      canonical p = true ∧ c.authority.writable p := by
    rw [exactSP,sp] at inside
    exact stack_slot_write c p inside
  have placed (i : Image) := selected.keeps_code (c.rights i) (ready.code i)
  have data : DataGrants c.authority negArgs mid := ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have args := walk_local neg_args_code neg_straight pc (placed .wrapper) (c.rights .wrapper) data facts.1.live
  have call := child_replay .negate atPC facts.1.live (args.keeps_code (c.rights .wrapper) (placed .wrapper))
    (c.rights .wrapper) (c.targets .negate) grants
  have argumentPC : prepared.rip = mid.rip+12#64 := facts.1.pc
  rw [argumentPC,exactSP] at call
  have path : LinkedReplay (wrapper base) c.authority mid (negateTrace mid) (negateCPU base mid) :=
    args.append call
  refine ⟨path,⟨rfl,facts.1.live,?_,?_,?_,?_,?_,?_,fun i => path.keeps_code (c.rights i) (placed i),?_⟩⟩
  · rw [scratch_shape]
    exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans (facts.2.2.trans (congrArg (· + 96#64) sp))
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans (facts.2.1.trans (by rw [point]; rfl))
  · exact (Regs.get_set_same prepared.regs .rsp (prepared.regs.get .rsp-8#64)).trans slot
  · change (prepared.mem.writeSize .q (prepared.regs.get .rsp-8#64) (Child.negate.resume base)).readSize .q
      ((prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rsp) = _
    rw [Regs.get_set_same,read64_write64]
    rfl
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)).trans (facts.1.point.trans point)
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r12)).trans (facts.1.mask.trans mask)
  · intro p away
    have valid : (callSlot c.cpu).Valid := (scale_windows c).linkValid
    have apart := Crypto.ARM64.Imported.caller_outside_delta _ valid p away
    rw [← slot] at apart
    exact (Crypto.HMACSHA256.X86_64.store64_outside prepared.mem _ _ p apart).trans
      (congrArg (fun m : Mem => m.read p) facts.1.mem)

end Crypto.BlsPsi2.X86_64.ADX
