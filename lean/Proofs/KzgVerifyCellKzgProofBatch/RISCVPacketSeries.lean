import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketGate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

open Crypto.Kzg.G1Fft.RISCV64.Session
variable {z y m n : CPU} {p : Address} {xs ys fs gs : Events}

structure Series (c : Context) (l : Layout) (v : Input) (p : Address)
    (s : CPU) (xs ys fs gs : Events) (t u m n : CPU) where
  neg : Negate c l v p s
  flipped : Neg.Serial neg.child xs t
  difference : Addition c false l v p t ys u
  sum : Addition c true l v p u fs m
  last : Twist c l v p m
  written : Twisted last gs n

def seriesLog (c : Context) (s t u m : CPU) (xs ys fs gs : Events) :=
  enterLog c .flip s ++ xs ++ enterLog c .subtract t ++ ys ++
  enterLog c .sum u ++ fs ++ enterLog c .twist m ++ gs

def seriesCost (c : Context) :=
  4 * 7 + Neg.cost + 2 * addCost c + 359

variable (h : Series c l v p s xs ys fs gs t u m n)
include h

theorem Series.calls :
    Path c s (enterLog c .flip s) (entered c .flip s) ∧
    Path c t (enterLog c .subtract t) (entered c .subtract t) ∧
    Path c u (enterLog c .sum u) (entered c .sum u) ∧
    Path c m (enterLog c .twist m) (entered c .twist m) :=
  ⟨h.neg.here.path,h.difference.facts.1.path,h.sum.facts.1.path,h.last.here.path⟩

theorem Series.same {i j k r : CPU} (other : Series c l v p w xs ys fs gs i j k r) :
    seriesLog c s t u m xs ys fs gs = seriesLog c w i j k xs ys fs gs := by
  have e : enterLog c .subtract t = enterLog c .subtract i :=
    (h.difference.facts.1.paired other.difference.facts.1).1
  have f : enterLog c .sum u = enterLog c .sum j :=
    (h.sum.facts.1.paired other.sum.facts.1).1
  rw [seriesLog,seriesLog,(h.neg.here.paired other.neg.here).1,e,f,
    (h.last.here.paired other.last.here).1]

theorem Series.bound :
    (seriesLog c s t u m xs ys fs gs).length ≤ seriesCost c := by
  have a := (h.neg.here.paired h.neg.here).2
  have b : (enterLog c .subtract t).length ≤ 7 :=
    (h.difference.facts.1.paired h.difference.facts.1).2
  have d : (enterLog c .sum u).length ≤ 7 :=
    (h.sum.facts.1.paired h.sum.facts.1).2
  have e := (h.last.here.paired h.last.here).2
  have neg := Neg.Route.length h.flipped.path
  have sub := h.difference.facts.2.1
  have add := h.sum.facts.2.1
  have twist := h.written.serial.bound
  simp only [seriesLog,List.length_append,seriesCost]
  omega

theorem Series.returned :
    n.pc = c.base + 1310#64 ∧ Bank l p n ∧
    n.reg 26 = Assembly.pairs (l.scratch v) :=
  h.last.returned h.written

#print axioms Series.calls
#print axioms Series.same
#print axioms Series.bound
#print axioms Series.returned
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
