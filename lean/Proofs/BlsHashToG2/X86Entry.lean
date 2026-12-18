import Proofs.BlsHashToG2.X86Report
import Proofs.BlsHashToG2Point.X86Initial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}

structure View (l : Layout) (a s : Cpu) : Prop where
  access : Retained (byteView a.mem) (byteView s.mem)
  fixed : ∀ p, ¬l.work.Contains p → ¬l.out.Contains p → ¬(stackRegion (a.regs.get .rsp) 3064).Contains p →
    (byteView s.mem).cells p = (byteView a.mem).cells p

theorem View.stack (f : Frame (a.regs.get .rsp) 3064 (byteView a.mem) (byteView s.mem)) : View l a s :=
  ⟨f.access,fun p _ _ h => f.outside p h⟩

theorem View.refl (a : Cpu) : View l a a :=
  ⟨⟨rfl,fun _ _ h => h⟩,fun _ _ _ _ => rfl⟩

def start (a : Cpu) := execute capture a
def gateEnd (a : Cpu) := afterGate (start a)

structure Entry (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  inputs : Inputs l msg dst a
  pc : a.rip = base
  live : a.ms = none
  link : Link l a
  save : ∀ i < 6, ∀ p, DataByte ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false, a.regs.get .rsp - 248#64 + 200#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  msgRead : ∀ p, DataByte (rd (msg.region.base+16#64)) p → canonical p = true ∧ auth.readable p
  dstRead : ∀ p, DataByte (rd (dst.region.base+16#64)) p → canonical p = true ∧ auth.readable p
  sizeRead : ∀ p, DataByte (rd l.scratch.base) p → canonical p = true ∧ auth.readable p
  reject : canonical (base+309#64) = true
  code : CodeAuthority (instructions fast) base auth
  image : ∀ s, View l a s → loaded (instructions fast) base s

variable {auth : Authority}

theorem Entry.capture (p : Entry l msg dst base fast auth a) : Captured a (start a) :=
  capture_effect a p.live

theorem Entry.header (p : Entry l msg dst base fast auth a) (h : Captured a s) :
    Wrapper.HeaderAccess auth s := by
  intro access hit
  simp only [Wrapper.headerRows,h.work,h.savedMsg,h.savedDst,p.inputs.work,p.inputs.message,
    p.inputs.domain,List.flatten_cons,List.flatten_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact p.msgRead
  · exact p.dstRead
  · exact p.sizeRead

theorem Entry.grants (p : Entry l msg dst base fast auth a) (e : Exit a s) :
    BlsG1Uncompress.X86_64.DataGrants auth finish s := by
  apply Wrapper.return_grants auth s e.live
  rw [e.stack]
  exact p.restore

theorem Entry.saved (p : Entry l msg dst base fast auth a) : View l a (start a) :=
  View.stack (saved_frame p.inputs.room (p.capture))

theorem View.gate (h : View l a s) : View l a (afterGate s) :=
  ⟨h.access,h.fixed⟩

theorem Entry.gated (p : Entry l msg dst base fast auth a) : View l a (gateEnd a) :=
  p.saved.gate

#print axioms View.stack
#print axioms View.refl
#print axioms Entry.capture
#print axioms Entry.header
#print axioms Entry.grants
#print axioms Entry.saved
#print axioms View.gate
#print axioms Entry.gated

end Crypto.BlsHashToG2.X86_64.Stages
