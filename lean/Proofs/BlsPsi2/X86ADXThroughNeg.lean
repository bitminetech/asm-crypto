import Proofs.BlsPsi2.X86ADXNegValues
import Proofs.BlsFp2NegStandard.X86Trace

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment platformState)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure NegResult {base : Val} (c : Invocation base) (s t : Cpu) (route : Crypto.BlsFp2NegStandard.X86_64.Trace) : Prop where
  path : Crypto.BlsFp2NegStandard.X86_64.Path s c.authority s route.events t
  detail : Crypto.BlsFp2NegStandard.X86_64.Routes s c.authority route
  native : t = Crypto.BlsFp2NegStandard.X86_64.fullRun s
  value : (Crypto.BlsFp2NegStandard.X86_64.readCoefficients t (temporary (pointArea c.cpu).base).base).values =
    Crypto.BlsFp2Neg.reference (Crypto.BlsFp2NegStandard.X86_64.readCoefficients s (affineArea (scratch c.cpu).base 1).base).bytes
  pc : t.rip = base+223#64
  stack : t.regs.get .rsp = c.cpu.regs.get .rsp-248#64
  point : t.regs.get .rbx = c.cpu.regs.get .rdi
  mask : t.regs.get .r12 = finiteMask (finite c.cpu)
  live : t.ms = none
  platform : platformState t = platformState s
  outside : ∀ p, ¬(temporary (pointArea c.cpu).base).Contains p → ¬(negFrame c.cpu).Contains p →
    t.mem.read p = s.mem.read p

private theorem exit_mem (s : Cpu) (b : Crypto.BlsFp2NegStandard.X86_64.Boundary s) :
    (Crypto.BlsFp2NegStandard.X86_64.fullRun s).mem = (Crypto.BlsFp2NegStandard.X86_64.highReturn s).mem := by
  have h := Crypto.BlsFp2NegStandard.X86_64.upper_effect s b
  have retAddr : (Crypto.BlsFp2NegStandard.X86_64.highReturn s).regs.get .rsp+8#64+48#64 =
      (Crypto.BlsFp2NegStandard.X86_64.outerLink s).base := by
    rw [h.stack]
    simp [Crypto.BlsFp2NegStandard.X86_64.outerLink,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have safe : canonical ((Crypto.BlsFp2NegStandard.X86_64.highReturn s).mem.readSize .q
      ((Crypto.BlsFp2NegStandard.X86_64.highReturn s).regs.get .rsp+8#64+48#64)) = true := by
    rw [retAddr,Crypto.X86_64.byteView_read64]
    have eq : (Crypto.X86_64.byteView (Crypto.BlsFp2NegStandard.X86_64.highReturn s).mem).read64
        (Crypto.BlsFp2NegStandard.X86_64.outerLink s).base =
        (Crypto.X86_64.byteView s.mem).read64 (Crypto.BlsFp2NegStandard.X86_64.outerLink s).base := by
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro i
      let p := (Crypto.BlsFp2NegStandard.X86_64.outerLink s).base+BitVec.ofNat 64 i.val
      have inside := caller_region_contains_offset _ b.returnValid i.val i.isLt
      have dst := caller_outside_delta _ b.dstValid p (fun h => b.resultReturn p ⟨h,inside⟩)
      have stack := caller_outside_delta _ b.scratchValid p (fun h => b.scratchReturn p ⟨h,inside⟩)
      exact congrArg (fun q => some (none,q)) (Crypto.BlsFp2NegStandard.X86_64.outside_scratch_and_output s b p dst stack)
    rw [eq,← Crypto.X86_64.byteView_read64]
    exact b.returnCanonical
  have executed := Crypto.Poly1305.X86_64.caller_leave_execution (Crypto.BlsFp2NegStandard.X86_64.highReturn s)
    8#64 4 h.live safe
  exact (congrArg Cpu.mem executed).trans
    (Crypto.HMACSHA256.X86_64.restored_stack_and_link (Crypto.BlsFp2NegStandard.X86_64.highReturn s) 8#64 4).2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem neg_run {base : Val} {c : Invocation base} {s t : Cpu} (e : NegEntry c s t) (values : NegValues c t) :
    ∃ route, NegResult c t (Crypto.BlsFp2NegStandard.X86_64.fullRun t) route := by
  let g := neg_geometry e
  have b := neg_boundary e values.source values.pool
  obtain ⟨route,detail,path⟩ := Crypto.BlsFp2NegStandard.X86_64.run b (neg_placement e) (neg_grants e)
  have r := Crypto.BlsFp2NegStandard.X86_64.serial t b
  have link : (Crypto.BlsFp2NegStandard.X86_64.fullRun t).rip = t.mem.readSize .q (t.regs.get .rsp) := r.pc
  have s0 : (Crypto.BlsFp2NegStandard.X86_64.fullRun t).regs.get .rbx = t.regs.get .rbx := r.saved 0
  have s2 : (Crypto.BlsFp2NegStandard.X86_64.fullRun t).regs.get .r12 = t.regs.get .r12 := r.saved 2
  refine ⟨route,⟨path,detail,rfl,?_,link.trans e.link,?_,s0.trans e.point,s2.trans e.mask,r.live,path.platform,?_⟩⟩
  · rw [← e.dst,← e.src]
    change (Crypto.BlsFp2NegStandard.X86_64.readCoefficients (Crypto.BlsFp2NegStandard.X86_64.fullRun t)
      (Crypto.BlsFp2NegStandard.X86_64.destination t).base).values = _
    rw [Crypto.BlsFp2NegStandard.X86_64.final_words t b]
    exact Crypto.BlsFp2NegStandard.coefficients_reference _ b.leftBound
  · rw [r.stack,e.stack,callSlot_start,BitVec.sub_add_cancel]
  · intro p out stack
    have destAway := caller_outside_delta _ b.dstValid p (g.output.symm ▸ out)
    have frameAway := caller_outside_delta _ b.scratchValid p (g.stack.symm ▸ stack)
    exact (congrArg (fun m : Mem => m.read p) (exit_mem t b)).trans
      (Crypto.BlsFp2NegStandard.X86_64.outside_scratch_and_output t b p destAway frameAway)

theorem neg_retire {base : Val} {c : Invocation base} {prior s t : Cpu} {route}
    (e : NegEntry c prior s) (result : NegResult c s t route)
    (env : Environment (scope base c.cpu)) (tick : Nat) (m : Mem)
    (agree : KeepsBorrowed (scope base c.cpu) s.mem.read m.read) :
    ∃ finish, Crypto.BlsFp2NegStandard.X86_64.ScheduledPath s c.authority env tick
      {s with mem := m} route.events {t with mem := finish} ∧ KeepsBorrowed (scope base c.cpu) t.mem.read finish.read := by
  have held : Crypto.BlsFp2NegStandard.X86_64.ImageBorrow s (scope base c.cpu) := by
    refine ⟨fun i off limit => ?_⟩
    rw [neg_image_address (origin := c.cpu) e.pc]
    exact .inl (.inl ⟨.negate i,caller_region_contains_offset _ (c.valid (.negate i)) off limit⟩)
  exact result.path.scheduled env c.permissions held tick m agree

end Crypto.BlsPsi2.X86_64.ADX
