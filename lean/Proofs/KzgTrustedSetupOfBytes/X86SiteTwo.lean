import Proofs.KzgTrustedSetupOfBytes.X86NativeTwo
import Proofs.BlsMillerLoop.Alignment
import Proofs.KzgTrustedSetupOfBytes.X86Landing

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages.G2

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
open Crypto.BlsG2Uncompress.X86_64
open Wrapper (target)

abbrev ParserSite := BlsCoreVerifyPoint.X86_64.Stages.ParserSite

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (savedBase)

theorem encoding (p : Entry l base fast auth a) (h : AtCall l base a s c i) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 96) :
    callerEncoded t = block 96 (c.data v) i.val :=
  Series.encoded (c := c) (i := i) w (j.contents p h) sz j.input

theorem region_out (j : Landed l base fast a s t c i) (w : c.width = 96) :
    callerOutput t = c.output l i :=
  Series.output_region (c := c) (i := i) (l := l) w j.output

theorem region_frame (j : Landed l base fast a s t c i) :
    callerFrame t = stackRegion (stack a).child 1728 := by
  change stackRegion (t.regs.get .rsp) 1728 = _
  rw [j.sp]

theorem parser_call (p : Entry l base fast auth a) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 96)
    (u : ParserSite fast (target c fast base) auth t) : CallerResources fast (target c fast base) auth t := by
  have v := p.inputs
  have g := c.output_valid v.valid i
  have iv := c.input_valid l sz i
  have src : callerInput t = c.input l i := Series.input_region (c := c) (i := i) (l := l) w j.input
  have dst := region_out j w
  have cap : 1728 ≤ (stack a).depth := by change 1728 ≤ 1816;decide
  have room : 1728 ≤ (t.regs.get .rsp).toNat := by rw [j.sp];exact cap.trans (Stack.available v.room)
  have outStack : (callerFrame t).Disjoint (callerOutput t) := by
    rw [region_frame j,dst]
    exact v.child_output (c := c) i cap

  have link : (callerLink t).Valid := by
    rw [callerLink,j.sp]
    exact Stack.link_valid v.room

  have outside : ∀ m < 96, 48 ≤ (t.regs.get .rdi + BitVec.ofNat 64 m - savedBase t).toNat := by
    intro m hm
    have held := caller_region_contains_offset _ iv m (by change m < c.width; rwa [w])
    rw [j.input,savedBase,j.sp]
    have fit : 48 ≤ (stack a).depth := by change 48 ≤ 1816;decide
    exact caller_outside_delta _ (Stack.child_valid v.room fit)
      _ (fun hit => v.child_input (c := c) sz i fit _ ⟨hit,held⟩)
  exact ⟨⟨by rw [BitVec.add_zero];exact j.pc,j.live,u.image,u.entry,u.save,u.read,outside⟩,room,u.aligned,
    by rw [src];exact c.input_aligned l i,by rw [dst];exact c.output_aligned v.valid i,by rw [src];exact iv,
    by rw [dst];exact g,link,u.codeValid,u.loaded,outStack,u.separate,u.invalid,u.finite,u.placement⟩

#print axioms encoding
#print axioms region_out
#print axioms region_frame
#print axioms parser_call

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages.G2
