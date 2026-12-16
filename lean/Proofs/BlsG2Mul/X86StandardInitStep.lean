import Proofs.BlsG2Mul.X86StandardChildSteps
import Proofs.BlsG2Mul.X86StandardInitTrace

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Double (pointRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open EthLib.Cryptography.Bls (G1)
variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c : Invocation base} {s t : Cpu}

def InitSite.destination : InitSite → Slot | .start => .acc | _ => .selected

theorem Active.target (a : Active c s) (k : InitSite) : k.target s = k.destination.addr c.cpu := by
  unfold InitSite.target
  rw [a.sp]
  cases k <;> simp [InitSite.dst,InitSite.destination,Slot.addr]

theorem one_literal (p : Val) : oneRegion p = ⟨InitSite.oneLiteral p,48⟩ := by
  change Region.mk (BlsG2Add.X86_64.oneRegion (addBase p)).base 48 = _
  rw [one_location]
  rfl

theorem Active.ready (a : Active c s) (k : InitSite)
    (ip : s.rip = base+BitVec.ofNat 64 (k.pos false)) : k.Ready base c.authority s := by
  refine ⟨⟨ip,a.live,a.code,⟨c.access.code,c.wx⟩⟩,?_,?_,?_,?_,?_⟩
  · rw [a.target]
    exact c.valid _
  · rw [← one_literal]; exact c.oneValid
  · rw [a.target,← one_literal]; exact c.slot_away _ c.outOne c.stackOne
  · intro i j hj
    have read := c.readOne
    have valid := c.oneValid
    rw [one_literal] at read valid
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact read _ (caller_region_contains_offset _ valid _ (by change _ < 48; omega))
  · intro i j hj
    rw [a.target,BitVec.add_assoc,← BitVec.ofNat_add]
    exact c.slot_write k.destination _ (caller_region_contains_offset _ (c.valid _) _ (by change _ < 288; omega))

theorem Active.advanceSlot (a : Active c s) (i : Slot) (live : t.ms = none)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (res : t.regs.get .rbx = s.regs.get .rbx)
    (key : t.regs.get .r13 = s.regs.get .r13) (src : t.regs.get .rbp = s.regs.get .rbp)
    (frame : ∀ p, ¬(i.region c.cpu).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    Active c t :=
  ⟨a.toCurrent.advance live (fun p hp => frame p (fun hit => hp (c.slot_exclusive i p hit))),
    sp.trans a.sp,res.trans a.res,key.trans a.key,src.trans a.src,fun p hit =>
    (byte_from_cells (frame p (fun st => c.slot_saved i p ⟨st,hit⟩))).trans (a.slots p hit)⟩

structure InitStep (c : Invocation base) (k : InitSite) (s : Cpu) : Prop where
  run : Path c.cpu c.authority s (k.events s) (k.done s)
  active : Active c (k.done s)
  pc : (k.done s).rip = base+BitVec.ofNat 64 k.next
  counter : (k.done s).regs.get .r12 = s.regs.get .r12
  value : Holds (byteView (k.done s).mem) (k.destination.addr c.cpu) G1.zero
  frame : ∀ p, ¬(k.destination.region c.cpu).Contains p →
    (byteView (k.done s).mem).cells p = (byteView s.mem).cells p

attribute [local irreducible] InitSite.done

theorem Active.initialize (a : Active c s) (k : InitSite)
    (ip : s.rip = base+BitVec.ofNat 64 (k.pos false)) : InitStep c k s := by
  obtain ⟨path,site,held,memory⟩ := InitSite.replay (a.ready k ip)
  rw [a.target] at memory
  have frame (p : Val) (away : ¬(k.destination.region c.cpu).Contains p) :
      (byteView (k.done s).mem).cells p = (byteView s.mem).cells p := by
    rw [memory,initialized]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (c.valid k.destination) _ away)
  refine ⟨Path.wrapper (c := c) path,a.advanceSlot k.destination site.live
    (held _ (by decide) (by decide) (by decide)) (held _ (by decide) (by decide) (by decide))
    (held _ (by decide) (by decide) (by decide)) (held _ (by decide) (by decide) (by decide)) frame,
    site.pc,held _ (by decide) (by decide) (by decide),?_,frame⟩
  rw [memory]
  have one := a.toCurrent.one
  rw [one_literal] at one
  exact initialized_value one

#print axioms Active.initialize
end Crypto.BlsG2Mul.Standard.X86_64
