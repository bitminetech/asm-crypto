import Proofs.KzgTrustedSetupOfBytes.ARMNativeTwo
import Proofs.BlsMillerLoop.Alignment
import Proofs.KzgTrustedSetupOfBytes.ARMLanding

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.G2

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Crypto.Baseline.Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)


variable {b : State}

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG2Uncompress.ARM64

abbrev ParserSite := BlsCoreVerifyPoint.ARM64.Stages.ParserSite

theorem encoding (p : Entry l base a) (h : AtCall l base fast a s c i) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 96) :
    inputBytes t = block 96 (c.data v) i.val :=
  Series.encoded (c := c) (i := i) w (j.contents p h) sz j.input

theorem region_out (j : Landed l base fast a s t c i) (w : c.width = 96) :
    output t = c.output l i :=
  Series.output_region (c := c) (i := i) (l := l) w j.output

theorem region_frame (j : Landed l base fast a s t c i) :
    frame t = stackRegion (stack a).child 1824 := by
  change stackRegion (t.sp) 1824 = _
  rw [j.sp]

def parser_call (p : Entry l base a) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 96)
    (u : ParserSite (target c base) t) : ImageInvocation (target c base) := by
  have v := p.inputs
  have g := c.output_valid v.valid i
  have iv := c.input_valid l sz i
  have src : input t = c.input l i := Series.input_region (c := c) (i := i) (l := l) w j.input
  have dst := region_out j w
  have cap : 1824 ≤ (stack a).depth := by change 1824 ≤ 1920;decide
  have room : 1824 ≤ (t.sp).toNat := by rw [j.sp];exact cap.trans (Stack.available v.room)
  have outStack : (frame t).Disjoint (output t) := by
    rw [region_frame j,dst]
    exact v.child_output (c := c) i cap

  exact ⟨t,j.pc,j.live,u.pc,u.stack,u.link,by rw [src];exact c.input_aligned l i,
    by rw [dst];exact c.output_aligned v.valid i,room,by rw [src];exact iv,by rw [dst];exact g,
    u.validCode,u.validLiteral,u.alignedLiteral,outStack,u.separated,u.loaded,u.readInput,
    u.writeOutput,u.readFrame,u.writeFrame,u.readLiteral,u.literals⟩

theorem parser_cpu (p : Entry l base a) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 96)
    (u : ParserSite (target c base) t) : (parser_call p j sz w u).cpu = t := rfl

#print axioms encoding
#print axioms region_out
#print axioms region_frame
#print axioms parser_cpu

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.G2
