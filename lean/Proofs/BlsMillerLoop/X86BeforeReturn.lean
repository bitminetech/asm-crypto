import Proofs.BlsMillerLoop.X86Begin

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

structure SamePublic (s t : X86.Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  args : buffers s = buffers t

omit [FeatureProfile] in
theorem SamePublic.frame (h : SamePublic s t) : stack s = stack t := by
  unfold stack;rw [h.sp]

structure BeforeReturn (s : Cpu) (auth : Authority) (t : X86.Cpu) (xs : List Pair) : Prop where
  active : Active s auth (buffers s) (stack s) t
  pos : t.rip = s.rip + 1285#64
  value : Holds (buffers s) (memory t) (evaluate xs)
  outside : Preserves (buffers s) (stack s) (memory s) (memory t)
  saved : Unchanged (Crypto.X86_64.byteView (spill s)) (memory t) (stack s).savedArea


theorem Entry.before (a : Entry s auth) (z : Captured s (captured s))
    (e : Engine s auth (buffers s) (stack s) (memory s) t)
    (_regs : Fixed (captured s) t)
    (frame : PassFrame (buffers s) (stack s) (memory (captured s)) (memory t))
    (pos : t.rip = s.rip + 1285#64)
    (value : Holds (buffers s) (memory t) (evaluate xs)) :
    BeforeReturn s auth t xs :=
  ⟨e.active,pos,value,((z.localWrite a.fits).fixed _ a.fits).trans frame.fixed,
    z.saved a.fits frame⟩

def beforeCost (n : Nat) := 13 + loopCost n

theorem Entry.paired {auth' : Authority} (a : Entry s auth) (d : Entry t auth') (same : SamePublic s t)
    (leftIn : AtEntry (buffers s) (memory s) xs)
    (rightIn : AtEntry (buffers t) (memory t) xs) :
    ∃ u w, ∃ es : List Event, es.length ≤ beforeCost (buffers s).count ∧
      Path s auth s es u ∧ Path t auth' t es w ∧
      BeforeReturn s auth u xs ∧ BeforeReturn t auth' w xs := by
  obtain ⟨p,x,ax,hx,mx⟩ := a.begin leftIn
  obtain ⟨q,y,ay,hy,my⟩ := d.begin rightIn
  have trace := capture_public same.pc same.sp a.live d.live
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

end Crypto.BlsMillerLoop.X86_64
