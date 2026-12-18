import Proofs.BlsG2MulNegX.X86Args

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 4000000
namespace Crypto.BlsG2MulNegX.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace called)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state callerStack)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG1Add.ARM64 (word_store_outside)
open Crypto.BlsG2MulNegXImage
open Crypto.BlsG2Mul (Holds)
variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c : Invocation base} {s u : Cpu}

theorem saved_eq (s : Cpu) : entrySaved s = slice (stackRegion s) 2632 48 := by
  change Region.mk (s.regs.get .rsp - 48#64) 48 = Region.mk (s.regs.get .rsp - 2680#64 + 2632#64) 48
  congr 1
  bv_omega

theorem link_base (s : Cpu) : (childLink s).base = activeStack s - 8#64 := by
  change s.regs.get .rsp - 2680#64 + 2616#64 = s.regs.get .rsp - 56#64 - 8#64
  bv_omega

namespace Invocation
variable (d : Invocation base)

theorem saved_valid : (entrySaved d.cpu).Valid := by
  rw [saved_eq]
  exact slice_valid _ _ _ (d.destValid .stack) (by change _ ≤ 2680;decide) (by decide)

theorem saved_inside (p : Val) (hit : (entrySaved d.cpu).Contains p) : (stackRegion d.cpu).Contains p := by
  rw [saved_eq] at hit
  exact slice_inside _ 2632 48 (d.destValid .stack) (by change _ ≤ 2680;decide) (by decide) p hit

theorem link_valid : (childLink d.cpu).Valid :=
  slice_valid _ 2616 8 (d.destValid .stack) (by change _ ≤ 2680;decide) (by decide)

theorem link_inside (p : Val) (hit : (childLink d.cpu).Contains p) : (stackRegion d.cpu).Contains p :=
  slice_inside _ 2616 8 (d.destValid .stack) (by change _ ≤ 2680;decide) (by decide) p hit

theorem link_saved : (childLink d.cpu).Disjoint (entrySaved d.cpu) := by
  rw [saved_eq]
  exact slices_disjoint _ 2616 8 2632 48 (d.destValid .stack) (by decide)
    (by change _ ≤ 2680;decide) (by decide) (by decide)

theorem active_aligned : (activeStack d.cpu).toNat % 16 = 0 := by
  have h := d.alignedStack
  unfold activeStack
  rw [BitVec.toNat_sub]
  change ((2^64 - 56 + (d.cpu.regs.get .rsp).toNat) % 2^64) % 16 = 0
  omega

end Invocation

structure Active (c : Invocation base) (s : Cpu) extends Current c s where
  sp : s.regs.get .rsp = activeStack c.cpu
  slots : ∀ p, (entrySaved c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p

structure Nested (c : Invocation base) (s : Cpu) extends Current c s where
  sp : s.regs.get .rsp = activeStack c.cpu - 8#64
  slots : ∀ p, (entrySaved c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p

def captured (s : Cpu) := enteredCaller s 8#64 4

structure Began (c : Invocation base) (s : Cpu) extends Active c s where
  path : Path c.cpu c.authority c.cpu (parentTrace capture c.cpu) s
  pc : s.rip = base+14#64
  src : s.regs.get .rdi = point c.cpu
  dst : s.regs.get .rsi = pos c.cpu
  other : s.regs.get .rdx = neg c.cpu

theorem begin_call (c : Invocation base) : Began c (captured c.cpu) := by
  have same : execute capture c.cpu = captured c.cpu := caller_enter_execution _ _ _ c.live
  obtain ⟨live,ip,regs,mem⟩ := entered_caller_state c.cpu 8#64 4
  have path := fragment_replay checked.1 (by simpa using c.pc) (current c).code ⟨c.access.code,c.wx⟩
    (capture_grants _ _ c.live c.saved_valid (fun p hit => c.writes .stack p (c.saved_inside p hit)))
    (by rw [same]; exact live.trans c.live)
  rw [same] at path
  refine ⟨⟨⟨live.trans c.live,?_⟩,?_,fun p _ => by rw [captured,mem]⟩,Path.wrapper (c := c) path,
    ip.trans (congrArg (· + 14#64) c.pc),?_,?_,?_⟩
  · intro p away
    have delta := caller_outside_delta _ c.saved_valid p (fun hit => away ⟨.stack,c.saved_inside p hit⟩)
    have keep := frame_saved_outside .entry c.cpu p delta
    rw [frame_saved_memory] at keep
    rw [captured,mem]; simp only [byteView,Arm64.Memory.ofFn,keep]
  · rw [captured,regs,Regs.get_set_same,callerStack,activeStack];bv_omega
  all_goals rw [captured,regs,Regs.get_set_ne _ _ _ _ (by decide)];rfl

theorem Active.writable (a : Active c s) (p : Val) (hit : DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p) :
    canonical p = true ∧ c.authority.writable p := by
  obtain ⟨j,fit,rfl⟩ := hit
  apply c.writes .stack _ ∘ c.link_inside _
  rw [a.sp,← link_base]
  exact caller_region_contains_offset _ c.link_valid _ fit

theorem Active.nested (a : Active c s) (ret : Val) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp-8#64)
    (memory : u.mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) ret) :
    Nested c u ∧ u.mem.readSize .q (u.regs.get .rsp) = ret := by
  have frame (p : Val) (away : ¬(childLink c.cpu).Contains p) :
      (byteView u.mem).cells p = (byteView s.mem).cells p := by
    rw [memory,byteView_write64,a.sp,← link_base]
    exact word_store_outside _ _ _ c.link_valid away
  have preserved := a.toCurrent.advance live (fun p hp => frame p (fun hit => hp ⟨.stack,c.link_inside p hit⟩))
  refine ⟨⟨preserved,sp.trans (congrArg (· - 8#64) a.sp),?_⟩,by rw [sp,memory,readSize_writeSize_q]⟩
  exact fun p hit => (BlsFp6Mul.X86_64.byte_from_cells (frame p (fun j => c.link_saved p ⟨j,hit⟩))).trans (a.slots p hit)

theorem Nested.aligned (h : Nested c s) : (s.regs.get .rsp).toNat % 16 = 8 := by
  rw [h.sp,BitVec.toNat_sub]
  have hw := c.active_aligned
  change ((2^64 - 8 + (activeStack c.cpu).toNat) % 2^64) % 16 = 8
  omega

theorem Current.input (h : Current c s) : Holds (byteView s.mem) (point c.cpu) (inputPoint c.cpu) :=
  c.canonicalInput.holds.preserve (c.sourceValid .point) (h.preserved .point)

#print axioms begin_call
end Crypto.BlsG2MulNegX.X86_64
