import Proofs.BlsMillerLoop.X86PointCost

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.Baseline (Authority)
variable [FeatureProfile] {auth rights : Authority}
variable {start other : X86.Cpu}
variable {b : Buffers} {k : Stack} {s t : X86.Cpu} {left right : List Row} {r : Row} {f : Fp12}

theorem DoubleArgs.paired (a : DoubleArgs b left.length s) (d : DoubleArgs b left.length t)
    (h : Walk b (memory s) false left (r::right) f)
    (g : Walk b (memory t) false left (r::right) f)
    (frame : Frame b k.full) (fits : k.fits) (room : 1144 ≤ k.depth)
    (sa : s.regs.get .rsp = k.child) (sd : t.regs.get .rsp = k.child)
    (pcL : s.rip = stepBase false start.rip) (pcR : t.rip = stepBase false other.rip)
    (origin : start.rip = other.rip)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp))
    (l : BlsMillerDouble.X86_64.Entry s auth) (u : BlsMillerDouble.X86_64.Entry t rights) :
    ∃ x y es, es.length ≤ doubleLimit ∧ Path start auth s es x ∧ Path other rights t es y ∧
      (Returned s x ∧ Impact b k (memory s) (memory x) ∧ Pending b (memory x) false left right r f) ∧
      (Returned t y ∧ Impact b k (memory t) (memory y) ∧ Pending b (memory y) false left right r f) := by
  obtain ⟨x,es,runL,recL,resL⟩ := a.physical h frame fits sa room pcL l
  obtain ⟨y,fs,runR,recR,resR⟩ := d.physical g frame fits sd room pcR u
  have sp := sa.trans sd.symm
  have loc := a.sameLayout d sp
  have pc : s.rip = t.rip := by rw [pcL,pcR,origin]
  have route := (a.route h).trans (d.route g).symm
  have equal : es = fs := by
    exact recL.public recR l u ⟨pc,sp,link,loc,route⟩
  subst fs
  refine ⟨x,y,es,?_,runL,runR,resL,resR⟩
  rw [recL.count]
  exact double_limit _

theorem AddArgs.paired (a : AddArgs b left.length s) (d : AddArgs b left.length t)
    (h : Walk b (memory s) true left (r::right) f)
    (g : Walk b (memory t) true left (r::right) f)
    (frame : Frame b k.full) (fits : k.fits) (room : 2712 ≤ k.depth)
    (sa : s.regs.get .rsp = k.child) (sd : t.regs.get .rsp = k.child)
    (pcL : s.rip = stepBase true start.rip) (pcR : t.rip = stepBase true other.rip)
    (origin : start.rip = other.rip)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp))
    (l : BlsMillerAdd.X86_64.Entry s auth) (u : BlsMillerAdd.X86_64.Entry t rights) :
    ∃ x y es, es.length ≤ addLimit ∧ Path start auth s es x ∧ Path other rights t es y ∧
      (Returned s x ∧ Impact b k (memory s) (memory x) ∧ Pending b (memory x) true left right r f) ∧
      (Returned t y ∧ Impact b k (memory t) (memory y) ∧ Pending b (memory y) true left right r f) := by
  obtain ⟨x,es,runL,recL,resL⟩ := a.physical h frame fits sa room pcL l
  obtain ⟨y,fs,runR,recR,resR⟩ := d.physical g frame fits sd room pcR u
  have sp := sa.trans sd.symm
  have loc := a.sameLayout d sp
  have pc : s.rip = t.rip := by rw [pcL,pcR,origin]
  have equal : es = fs := by
    exact recL.public recR l u ⟨pc,sp,link,loc⟩
  subst fs
  refine ⟨x,y,es,?_,runL,runR,resL,resR⟩
  exact Nat.le_of_eq recL.count

#print axioms DoubleArgs.paired
#print axioms AddArgs.paired

end Crypto.BlsMillerLoop.X86_64
