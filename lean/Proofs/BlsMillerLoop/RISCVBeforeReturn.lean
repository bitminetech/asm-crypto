import Proofs.BlsMillerLoop.RISCVBegin

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

structure SamePublic (s t : Crypto.RISCV64.CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2 = t.reg 2
  link : s.reg 1 = t.reg 1
  args : buffers s = buffers t


theorem SamePublic.frame (h : SamePublic s t) : stack s = stack t := by
  unfold stack;rw [h.sp]

structure BeforeReturn (s : CPU) (t : Crypto.RISCV64.CPU) (xs : List Pair) : Prop where
  active : Active s (buffers s) (stack s) t
  pos : t.pc = s.pc + 354#64
  value : Holds (buffers s) (memory t) (evaluate xs)
  outside : Preserves (buffers s) (stack s) (memory s) (memory t)
  saved : Unchanged (spill s) (memory t) (stack s).savedArea
  s3 : t.reg 3 = s.reg 3
  s4 : t.reg 4 = s.reg 4

theorem Entry.before (a : Entry s) (z : Captured s (captured s))
    (e : Engine s (buffers s) (stack s) (memory s) t)
    (regs : Fixed (captured s) t)
    (frame : PassFrame (buffers s) (stack s) (memory (captured s)) (memory t))
    (pos : t.pc = s.pc + 354#64)
    (value : Holds (buffers s) (memory t) (evaluate xs)) :
    BeforeReturn s t xs :=
  ⟨e.active,pos,value,((z.localWrite a.fits).fixed _ a.fits).trans frame.fixed,
    z.saved a.fits frame,regs.s3.trans z.s3,regs.s4.trans z.s4⟩

def beforeCost (n : Nat) := 20 + loopCost n

theorem Entry.paired (a : Entry s) (d : Entry t) (same : SamePublic s t)
    (leftIn : AtEntry (buffers s) (memory s) xs)
    (rightIn : AtEntry (buffers t) (memory t) xs) :
    ∃ u w, ∃ es : Trace, es.length ≤ beforeCost (buffers s).count ∧
      Path s s es u ∧ Path t t es w ∧
      BeforeReturn s u xs ∧ BeforeReturn t w xs := by
  obtain ⟨p,x,ax,hx,mx⟩ := a.begin leftIn
  obtain ⟨q,y,ay,hy,my⟩ := d.begin rightIn
  have trace := capture_public same.pc same.sp
  rw [← trace] at q
  rw [← same.args,← same.frame] at ay hy my
  obtain ⟨u,w,tail,small,r1,r2,au,aw,cu,cw,iu,iw,pu,pw,hu,hw⟩ :=
    ax.loop ay same.pc hx hy mx my
  rw [same.args,same.frame] at aw iw
  rw [same.args] at hw
  refine ⟨_,_,_,?_,p.append r1,q.append r2,a.before x au cu iu pu hu,d.before y aw cw iw pw hw⟩
  rw [List.length_append,capture_size]
  exact Nat.add_le_add_left small _

#print axioms SamePublic.frame
#print axioms Entry.before
#print axioms Entry.paired

end Crypto.BlsMillerLoop.RISCV64
