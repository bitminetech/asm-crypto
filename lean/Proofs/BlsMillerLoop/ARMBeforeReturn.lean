import Proofs.BlsMillerLoop.ARMBegin

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

structure SamePublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  args : buffers s = buffers t


theorem SamePublic.frame (h : SamePublic s t) : stack s = stack t := by
  unfold stack;rw [h.sp]

structure BeforeReturn (base : Word) (s : Arm64.State) (t : Arm64.State) (xs : List Pair) : Prop where
  active : Active base (buffers s) (stack s) t
  pos : t.pc = base + 628#64
  value : Holds (buffers s) (memory t) (evaluate xs)
  outside : Preserves (buffers s) (stack s) (memory s) (memory t)
  saved : Unchanged (spill s) (memory t) (stack s).savedArea
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  vregs : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tpidrEl0 : t.tpidrEl0 = s.tpidrEl0

theorem Entry.before (a : Entry base s) (z : Captured s (captured s))
    (e : Engine base (buffers s) (stack s) (memory s) t)
    (regs : Fixed (captured s) t)
    (frame : PassFrame (buffers s) (stack s) (memory (captured s)) (memory t))
    (pos : t.pc = base + 628#64)
    (value : Holds (buffers s) (memory t) (evaluate xs)) :
    BeforeReturn base s t xs :=
  ⟨e.active,pos,value,((z.localWrite a.fits).fixed _ a.fits).trans frame.fixed,
    z.saved a.fits frame,regs.x18.trans z.x18,regs.vregs.trans z.vregs,regs.fpsr.trans z.fpsr,regs.tpidrEl0.trans z.tpidrEl0⟩

def beforeCost (n : Nat) := 13 + loopCost n

theorem Entry.paired (a : Entry base s) (d : Entry base t) (same : SamePublic s t)
    (leftIn : AtEntry (buffers s) (memory s) xs)
    (rightIn : AtEntry (buffers t) (memory t) xs) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ beforeCost (buffers s).count ∧
      Path base s es u ∧ Path base t es w ∧
      BeforeReturn base s u xs ∧ BeforeReturn base t w xs := by
  obtain ⟨p,x,ax,hx,mx⟩ := a.begin leftIn
  obtain ⟨q,y,ay,hy,my⟩ := d.begin rightIn
  have trace := capture_public same.pc same.sp a.aligned a.stackAligned
    (capture_grants a.fits a.access) (capture_grants d.fits d.access)
  rw [← trace] at q
  rw [← same.args,← same.frame] at ay hy my
  obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
    ax.loop ay hx hy mx my
  rw [same.args,same.frame] at aw iw
  rw [same.args] at hw
  refine ⟨_,_,_,?_,p.append r1,q.append r2,a.before x au cu iu pu hu,d.before y aw cw iw pw hw⟩
  rw [List.length_append,capture_size]
  exact Nat.add_le_add_left small _

#print axioms SamePublic.frame
#print axioms Entry.before
#print axioms Entry.paired

end Crypto.BlsMillerLoop.ARM64
