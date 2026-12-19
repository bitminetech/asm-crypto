import Proofs.KzgTrustedSetupOfBytes.X86NativeOne
import Proofs.BlsMillerLoop.Alignment
import Proofs.KzgTrustedSetupOfBytes.X86Landing

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages.G1

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)


variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.X86_64
open Wrapper (target)

structure ParserSite (fast : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  image : CallerImage fast base s
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  separate : ∀ p, (callerScope fast base s).exclusive p → ¬(callerScope fast base s).shared p
  canonicalBorrow : ∀ p, (callerScope fast base s).protected p → canonical p = true
  readBorrow : ∀ p, callerReadAt fast base s p → rights.readable p
  writeBorrow : ∀ p, (callerScope fast base s).exclusive p → rights.writable p
  executeCode : ∀ p, linkedCode fast base p → rights.executable p

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (savedBase)

theorem encoding (p : Entry l base fast auth a) (h : AtCall l base a s c i) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 48) :
    callerEncoded t = block 48 (c.data v) i.val :=
  Series.encoded (c := c) (i := i) w (j.contents p h) sz j.input

theorem region_out (j : Landed l base fast a s t c i) (w : c.width = 48) :
    callerOutput t = c.output l i :=
  Series.output_region (c := c) (i := i) (l := l) w j.output

theorem region_frame (j : Landed l base fast a s t c i) :
    callerFrame t = stackRegion (stack a).child 1368 := by
  change stackRegion (t.regs.get .rsp) 1368 = _
  rw [j.sp]

theorem parser_call (p : Entry l base fast auth a) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 48)
    (u : ParserSite fast (target c fast base) auth t) : CallerResources fast (target c fast base) auth t := by
  have v := p.inputs
  have g := c.output_valid v.valid i
  have iv := c.input_valid l sz i
  have src : callerInput t = c.input l i := Series.input_region (c := c) (i := i) (l := l) w j.input
  have dst := region_out j w
  have cap : 1368 ≤ (stack a).depth := by change 1368 ≤ 1816;decide
  have room : 1368 ≤ (t.regs.get .rsp).toNat := by rw [j.sp];exact cap.trans (Stack.available v.room)
  have outStack : (callerFrame t).Disjoint (callerOutput t) := by
    rw [region_frame j,dst]
    exact v.child_output (c := c) i cap

  have link : (callerLink t).Valid := by
    rw [callerLink,j.sp]
    exact Stack.link_valid v.room

  exact ⟨u.image,j.pc,j.live,room,u.stackAligned,u.returnTarget,by rw [src];exact iv,
    by rw [dst];exact g,link,outStack,u.separate,u.canonicalBorrow,u.readBorrow,u.writeBorrow,u.executeCode⟩

#print axioms encoding
#print axioms region_out
#print axioms region_frame
#print axioms parser_call

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages.G1
