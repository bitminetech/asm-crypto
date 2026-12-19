import Proofs.BlsSign.Decoded
import Proofs.BlsSign.X86Arrival
import Proofs.BlsSign.X86Branches
import Proofs.BlsSign.X86Report
import Proofs.BlsHashToG2Point.X86Initial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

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

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}

structure View (l : Layout) (a s : Cpu) : Prop where
  access : Retained (byteView a.mem) (byteView s.mem)
  fixed : ∀ p, ¬l.work.Contains p → ¬l.out.Contains p → ¬(stackRegion (a.regs.get .rsp) 2904).Contains p →
    (byteView s.mem).cells p = (byteView a.mem).cells p

theorem View.stack (f : Frame (a.regs.get .rsp) 2904 (byteView a.mem) (byteView s.mem)) : View l a s :=
  ⟨f.access,fun p _ _ h => f.outside p h⟩

theorem View.refl (a : Cpu) : View l a a :=
  ⟨⟨rfl,fun _ _ h => h⟩,fun _ _ _ _ => rfl⟩

def start (a : Cpu) := execute capture a

structure Entry (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  inputs : Inputs l msg dst a
  pc : a.rip = base
  live : a.ms = none
  link : Link l a
  save : ∀ i < 6, ∀ p, DataByte ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false, a.regs.get .rsp - 88#64 + 40#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  msgRead : ∀ p, DataByte (rd (msg.region.base+16#64)) p → canonical p = true ∧ auth.readable p
  literal : dst.region.base = base + 41168#64
  sizeRead : ∀ p, DataByte (rd l.scratch.base) p → canonical p = true ∧ auth.readable p
  failed : canonical (base+134#64) = true
  reject : canonical (base+149#64) = true
  code : CodeAuthority (instructions fast) base auth
  image : ∀ s, View l a s → loaded (instructions fast) base s

variable {auth : Authority}

theorem Entry.capture (p : Entry l msg dst base fast auth a) : Captured a (start a) :=
  capture_effect a p.live

theorem Entry.grants (p : Entry l msg dst base fast auth a) (e : Exit a s) :
    BlsG1Uncompress.X86_64.DataGrants auth finish s := by
  apply Wrapper.return_grants auth s e.live
  rw [e.stack]
  exact p.restore

theorem Entry.saved (p : Entry l msg dst base fast auth a) : View l a (start a) :=
  View.stack (saved_frame p.inputs.room (p.capture))

theorem View.gate (h : View l a s) : View l a (afterGate s) :=
  ⟨h.access,h.fixed⟩

open Crypto.HMACSHA256.X86_64 (pushedMemory)

def inputKey (l : Layout) (a : Cpu) := Crypto.Kzg.FrFromDigest.digestAt (byteView a.mem) l.key

structure ParsedFrame (l : Layout) (msg : Input l.child l.msg) (a s : Cpu) : Prop where
  data : Decoded l (a.regs.get .rsp) 2904 48 40 (byteView a.mem) (byteView (pushedMemory a 6)) (byteView s.mem)
  stack : s.regs.get .rsp = a.regs.get .rsp - 88#64
  message : s.regs.get .rbp = msg.region.base
  work : s.regs.get .r12 = l.scratch.base
  signature : s.regs.get .r13 = l.output
  live : s.ms = none

theorem ParsedFrame.view (h : ParsedFrame l msg a s) : View l a s := View.stack h.data.frame

theorem ParsedFrame.header (p : Entry l msg dst base fast auth a) (h : ParsedFrame l msg a s) :
    Wrapper.HeaderAccess auth s := by
  intro access hit
  simp only [Wrapper.headerRows,h.work,h.message,List.flatten_cons,List.flatten_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact p.msgRead
  · exact p.sizeRead

#print axioms View.stack
#print axioms View.refl
#print axioms Entry.capture
#print axioms Entry.grants
#print axioms Entry.saved
#print axioms View.gate
#print axioms ParsedFrame.view
#print axioms ParsedFrame.header

end Crypto.BlsSign.X86_64.Stages
