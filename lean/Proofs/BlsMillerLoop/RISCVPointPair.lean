import Proofs.BlsMillerLoop.RISCVPointCost

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open EthLib.Cryptography.Bls (Fp12)
variable {start other : Crypto.RISCV64.CPU}
variable {b : Buffers} {k : Stack} {s t : Crypto.RISCV64.CPU} {left right : List Row} {r : Row} {f : Fp12}

theorem DoubleArgs.paired (a : DoubleArgs b left.length s) (d : DoubleArgs b left.length t)
    (h : Walk b (memory s) false left (r::right) f)
    (g : Walk b (memory t) false left (r::right) f)
    (frame : Frame b k.full) (fits : k.fits) (room : 1200 ≤ k.depth)
    (sa : s.reg 2 = k.child) (sd : t.reg 2 = k.child)
    (pcL : s.pc = stepBase false start.pc) (pcR : t.pc = stepBase false other.pc)
    (origin : start.pc = other.pc)
    (l : BlsMiller.RISCV64.Resources false s (BlsMillerDouble.RISCV64.locations s) 816)
    (u : BlsMiller.RISCV64.Resources false t (BlsMillerDouble.RISCV64.locations t) 816)
    (sl : (s.reg 1).toNat % 2 = 0) (tl : (t.reg 1).toNat % 2 = 0) :
    ∃ x y es, es.length ≤ doubleLimit ∧ Path start s es x ∧ Path other t es y ∧
      (Returned s x ∧ Impact b k (memory s) (memory x) ∧ Pending b (memory x) false left right r f) ∧
      (Returned t y ∧ Impact b k (memory t) (memory y) ∧ Pending b (memory y) false left right r f) := by
  obtain ⟨x,es,runL,recL,resL⟩ := a.physical h frame fits sa room pcL l sl
  obtain ⟨y,fs,runR,recR,resR⟩ := d.physical g frame fits sd room pcR u tl
  have sp := sa.trans sd.symm
  have loc := a.sameLayout d sp
  have pc : s.pc = t.pc := by rw [pcL,pcR,origin]
  have route := (a.route h).trans (d.route g).symm
  have clipped := (BlsMillerDouble.RISCV64.clip_flag s).trans (route.trans (BlsMillerDouble.RISCV64.clip_flag t).symm)
  have equal : es = fs := by
    exact recL.public recR ⟨pc,sp,loc,clipped⟩
  subst fs
  refine ⟨x,y,es,?_,runL,runR,resL,resR⟩
  rw [recL.count]
  exact double_limit _

theorem AddArgs.paired (a : AddArgs b left.length s) (d : AddArgs b left.length t)
    (h : Walk b (memory s) true left (r::right) f)
    (g : Walk b (memory t) true left (r::right) f)
    (frame : Frame b k.full) (fits : k.fits) (room : 2784 ≤ k.depth)
    (sa : s.reg 2 = k.child) (sd : t.reg 2 = k.child)
    (pcL : s.pc = stepBase true start.pc) (pcR : t.pc = stepBase true other.pc)
    (origin : start.pc = other.pc)
    (l : BlsMiller.RISCV64.Resources true s (BlsMillerAdd.RISCV64.locations s) 720)
    (u : BlsMiller.RISCV64.Resources true t (BlsMillerAdd.RISCV64.locations t) 720)
    (sl : (s.reg 1).toNat % 2 = 0) (tl : (t.reg 1).toNat % 2 = 0)
    (xs : BlsMillerAdd.RISCV64.Suffix (BlsMiller.RISCV64.sumAnchor s).pc s.mem)
    (ys : BlsMillerAdd.RISCV64.Suffix (BlsMiller.RISCV64.sumAnchor t).pc t.mem) :
    ∃ x y es, es.length ≤ addLimit ∧ Path start s es x ∧ Path other t es y ∧
      (Returned s x ∧ Impact b k (memory s) (memory x) ∧ Pending b (memory x) true left right r f) ∧
      (Returned t y ∧ Impact b k (memory t) (memory y) ∧ Pending b (memory y) true left right r f) := by
  obtain ⟨x,es,runL,recL,resL⟩ := a.physical h frame fits sa room pcL l sl xs
  obtain ⟨y,fs,runR,recR,resR⟩ := d.physical g frame fits sd room pcR u tl ys
  have sp := sa.trans sd.symm
  have loc := a.sameLayout d sp
  have pc : s.pc = t.pc := by rw [pcL,pcR,origin]
  have equal : es = fs := by
    exact recL.public recR ⟨pc,sp,loc⟩
  subst fs
  refine ⟨x,y,es,?_,runL,runR,resL,resR⟩
  exact Nat.le_of_eq recL.count

#print axioms DoubleArgs.paired
#print axioms AddArgs.paired

end Crypto.BlsMillerLoop.RISCV64
