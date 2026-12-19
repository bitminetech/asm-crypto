import Proofs.KzgTrustedSetupOfBytes.RISCVNativeOne
import Proofs.BlsMillerLoop.Alignment
import Proofs.KzgTrustedSetupOfBytes.RISCVLanding

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages.G1

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)


variable {b : CPU}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.RISCV64

structure ParserSite (base : Addr) (s : CPU) : Prop where
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  link : (s.reg 1#5 &&& ~~~(1#64)) = s.reg 1#5
  readInput : ∀ p, (callerInput s).Contains p → s.mem.canRead p 1 = true
  readStack : ∀ p, (callerStack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (callerStack s).Contains p → s.mem.canWrite p 1 = true
  image : CallerImage base s
  ram : ∀ p, (scope base s).protected p → Crypto.RISCV64.SailPort.RAMWindow p 1
  writable : OutputWritable s

theorem encoding (p : Entry l base a) (h : AtCall l base a s c i) (j : Landed l base a s t c i) (sz : Sized v) (w : c.width = 48) :
    callerBytes t = block 48 (c.data v) i.val :=
  Series.encoded (c := c) (i := i) w (j.contents p h) sz j.input

theorem region_out (j : Landed l base a s t c i) (w : c.width = 48) :
    callerOutput t = c.output l i :=
  Series.output_region (c := c) (i := i) (l := l) w j.output

theorem region_frame (j : Landed l base a s t c i) :
    callerStack t = stackRegion (stack a).child 1536 := by
  change stackRegion (t.reg 2#5) 1536 = _
  rw [j.sp]

theorem parser_call (p : Entry l base a) (j : Landed l base a s t c i) (sz : Sized v) (w : c.width = 48)
    (u : ParserSite (target c base) t) : Invocation (target c base) t := by
  have v := p.inputs
  have g := c.output_valid v.valid i
  have iv := c.input_valid l sz i
  have src : callerInput t = c.input l i := Series.input_region (c := c) (i := i) (l := l) w j.input
  have dst := region_out j w
  have cap : 1536 ≤ (stack a).depth := by change 1536 ≤ 2032;decide
  have room : 1536 ≤ (t.reg 2#5).toNat := by rw [j.sp];exact cap.trans (Stack.available v.room)
  have outStack : (callerStack t).Disjoint (callerOutput t) := by
    rw [region_frame j,dst]
    exact v.child_output (c := c) i cap

  have inStack : (callerStack t).Disjoint (callerInput t) := by
    rw [region_frame j,src]
    exact v.child_input (c := c) sz i cap
  have mem : CallerMemory t := by
    refine ⟨room,u.stackAligned,?_,?_,?_,?_,inStack,outStack,?_,u.readInput,u.readStack,u.writeStack⟩
    · change (t.reg 10).toNat % 8 = 0
      rw [j.input];exact c.input_aligned l i
    · change (t.reg 11).toNat % 8 = 0
      rw [j.output];exact c.output_aligned v.valid i
    · change (callerInput t).Valid
      rw [src];exact iv
    · change (callerOutput t).Valid
      rw [dst];exact g
    · change (callerOutput t).Disjoint (callerInput t)
      rw [dst,src]
      exact fun q hit => v.separate (c := c) sz i q ⟨hit.2,hit.1⟩
  exact ⟨j.pc,mem,u.image,u.ram,u.writable,u.link⟩

#print axioms encoding
#print axioms region_out
#print axioms region_frame
#print axioms parser_call

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages.G1
