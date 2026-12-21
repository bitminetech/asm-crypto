import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateTerm

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

structure Summand (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : CPU) (i j : Nat) (sum coeff : Array Fr) (s : CPU) : Prop where
  term : Term c l v p y es u i j sum coeff s
  image : Installed c s
  rights : Grants c .total s

def addEntry (c : Context) (s : CPU) := launch c .add (total s)
def addTrace (c : Context) (s : CPU) :=
  observations (code .total) s ++ trace c .add (total s)

variable (h : Summand c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] total

theorem Summand.pointers :
    sumArg s = (Accumulator.cell l v j).base ∧ tempArg s = (temp l v u).base := by
  rw [sumArg,tempArg,h.term.number,h.term.counters.2,h.term.bank.sp]
  refine ⟨Accumulator.slot_base _ _,?_⟩
  rfl

theorem Summand.ready :
    let t := total s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.pc = c.base + 946#64 ∧
    t.reg 10 = (Accumulator.cell l v j).base ∧
    t.reg 11 = (temp l v u).base ∧
    t.reg 12 = (Sum.sumSlot u).base ∧
    t.reg 25 = BitVec.ofNat 64 i ∧ t.reg 26 = (Accumulator.area l v).base ∧ t.reg 27 = BitVec.ofNat 64 j := by
  obtain ⟨keep,mem,pos,left,right,out,count,idx,buf⟩ := total_effect s
  refine ⟨keep,mem,?_,left.trans h.pointers.1,right.trans h.pointers.2,?_,idx.trans h.term.counters.1,buf.trans h.term.counters.2,count.trans h.term.number⟩
  · rw [pos,h.term.pc,BitVec.add_assoc];rfl
  · rw [out,h.term.bank.sp];rfl

theorem Summand.path :
    Path c s (observations (code .total) s) (total s) := by
  unfold total
  exact replay .total s h.term.pc h.image h.rights

theorem Summand.site : Site c .add (total s) :=
  ⟨h.ready.2.2.1,Blocks.keep h.path h.image⟩

theorem Summand.enter : Path c s (addTrace c s) (addEntry c s) :=
  h.path.append h.site.path

theorem Summand.paired (z : Summand c l v p y es w i j sum coeff t) :
    addTrace c s = addTrace c t := by
  have eq := total_trace s t (h.term.pc.trans z.term.pc.symm)
  have back := h.site.paired z.site
  rw [addTrace,addTrace,eq,back]

#print axioms Summand.pointers
#print axioms Summand.ready
#print axioms Summand.path
#print axioms Summand.site
#print axioms Summand.enter
#print axioms Summand.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
