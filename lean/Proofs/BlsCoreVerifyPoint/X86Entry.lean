import Proofs.BlsCoreVerifyPoint.X86Launch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}


def linkSlot (a : Cpu) : Region := ⟨a.regs.get .rsp,8⟩

structure Link (l : Layout) (a : Cpu) : Prop where
  valid : (linkSlot a).Valid
  work : l.work.Disjoint (linkSlot a)
  out : l.out.Disjoint (linkSlot a)
  stackAway : (stack a).full.Disjoint (linkSlot a)
  target : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true

structure Entry (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Val) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  inputs : Arguments l (stack a) msg dst
  data : Contents l msg dst (memory a)
  regs : EntryRegs l msg base a
  valid : BlsG1Neg.Valid (BlsG1Double.readPoint (memory a) l.point)
  literal : dst.region.base = base + BitVec.ofInt 64 x86DstDelta
  link : Link l a
  save : ∀ i < 6, ∀ p, DataByte ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false, (stack a).body + 24#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  push : ∀ p, DataByte ⟨true,(stack a).child,8⟩ p → canonical p = true ∧ auth.writable p
  output : ∀ p, DataByte ⟨true,l.valid,8⟩ p → canonical p = true ∧ auth.writable p
  header : ∀ p, DataByte ⟨true,l.work.base,8⟩ p → canonical p = true ∧ auth.writable p
  test : ∀ p, DataByte ⟨false,(stack a).body,8⟩ p → canonical p = true ∧ auth.readable p
  failed : canonical (base+671#64) = true
  targets : ∀ site : CallSite, canonical (site.target fast base) = true
  code : CodeAuthority (bytes fast) base auth
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → loaded (bytes fast) base s

theorem Entry.capture (p : Entry l msg dst base fast auth a) : Captured a (start a) :=
  capture_effect a p.regs.live

theorem Entry.effect (p : Entry l msg dst base fast auth a) : Effect l (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs.space p.capture

def cleared (a : Cpu) := updated false (start a)

structure Cleared (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) : Prop where
  active : Active l msg (stack a) s
  pc : s.rip = base + BitVec.ofNat 64 CallSite.parse.start
  trail : Trail l (stack a) (memory (start a)) (memory s)
  zero : (memory s).read64 l.valid = 0

theorem Entry.clear (p : Entry l msg dst base fast auth a) : Cleared l msg base a (cleared a) := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  obtain ⟨next,pc,mem⟩ := active.write (base := base) false pos
  refine ⟨next,pc,?_,?_⟩
  · unfold cleared
    rw [mem]
    exact Trail.clear p.inputs.space (by change 16 ≤ 72;decide) _
  · unfold cleared
    rw [mem]
    exact BlsPairingCheck.read_stored _ _ _

theorem Entry.after_clear (p : Entry l msg dst base fast auth a) :
    Effect l (stack a) (memory a) (memory (cleared a)) := p.effect.trans p.clear.trail.toEffect

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.clear
#print axioms Entry.after_clear

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
