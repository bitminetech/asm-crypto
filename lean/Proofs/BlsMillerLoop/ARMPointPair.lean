import Proofs.BlsMillerLoop.ARMPointCost

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
variable {base : Word}
variable {b : Buffers} {k : Stack} {s t : Arm64.State} {left right : List Row} {r : Row} {f : Fp12}

theorem DoubleArgs.paired (a : DoubleArgs b left.length s) (d : DoubleArgs b left.length t)
    (h : Walk b (memory s) false left (r::right) f)
    (g : Walk b (memory t) false left (r::right) f)
    (frame : Frame b k.full) (fits : k.fits) (room : 1248 ≤ k.depth)
    (sa : s.sp = k.child) (sd : t.sp = k.child)
    (link : s.readReg64 .lr = t.readReg64 .lr)
    (l : BlsMillerDouble.ARM64.Entry (stepBase false base) s) (u : BlsMillerDouble.ARM64.Entry (stepBase false base) t) :
    ∃ x y es, es.length ≤ doubleLimit ∧ Path base s es x ∧ Path base t es y ∧
      (Returned s x ∧ Impact b k (memory s) (memory x) ∧ Pending b (memory x) false left right r f) ∧
      (Returned t y ∧ Impact b k (memory t) (memory y) ∧ Pending b (memory y) false left right r f) := by
  obtain ⟨x,es,runL,recL,resL⟩ := a.physical h frame fits sa room l
  obtain ⟨y,fs,runR,recR,resR⟩ := d.physical g frame fits sd room u
  have sp := sa.trans sd.symm
  have loc := a.sameLayout d sp
  have route := (a.route h).trans (d.route g).symm
  have clipped := (BlsMillerDouble.ARM64.clip_flag (stepBase false base) s).trans (route.trans (BlsMillerDouble.ARM64.clip_flag (stepBase false base) t).symm)
  have equal : es = fs := by
    exact recL.public recR ⟨l.ctx.clip,l.aligned,l.live,l.pc⟩ ⟨u.ctx.clip,u.aligned,u.live,u.pc⟩
      ⟨sp,link,loc,clipped⟩
  subst fs
  refine ⟨x,y,es,?_,runL,runR,resL,resR⟩
  rw [recL.count]
  exact double_limit _

theorem AddArgs.paired (a : AddArgs b left.length s) (d : AddArgs b left.length t)
    (h : Walk b (memory s) true left (r::right) f)
    (g : Walk b (memory t) true left (r::right) f)
    (frame : Frame b k.full) (fits : k.fits) (room : 2816 ≤ k.depth)
    (sa : s.sp = k.child) (sd : t.sp = k.child)
    (link : s.readReg64 .lr = t.readReg64 .lr)
    (l : BlsMillerAdd.ARM64.Entry (stepBase true base) s) (u : BlsMillerAdd.ARM64.Entry (stepBase true base) t) :
    ∃ x y es, es.length ≤ addLimit ∧ Path base s es x ∧ Path base t es y ∧
      (Returned s x ∧ Impact b k (memory s) (memory x) ∧ Pending b (memory x) true left right r f) ∧
      (Returned t y ∧ Impact b k (memory t) (memory y) ∧ Pending b (memory y) true left right r f) := by
  obtain ⟨x,es,runL,recL,resL⟩ := a.physical h frame fits sa room l
  obtain ⟨y,fs,runR,recR,resR⟩ := d.physical g frame fits sd room u
  have sp := sa.trans sd.symm
  have loc := a.sameLayout d sp
  have equal : es = fs := by
    exact recL.public recR ⟨l.ctx.clip,l.aligned,l.live,l.pc⟩ ⟨u.ctx.clip,u.aligned,u.live,u.pc⟩
      ⟨sp,link,loc⟩
  subst fs
  refine ⟨x,y,es,?_,runL,runR,resL,resR⟩
  exact Nat.le_of_eq recL.count

#print axioms DoubleArgs.paired
#print axioms AddArgs.paired

end Crypto.BlsMillerLoop.ARM64
