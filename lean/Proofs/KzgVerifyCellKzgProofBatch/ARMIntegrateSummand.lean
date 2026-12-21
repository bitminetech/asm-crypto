import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateTerm

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

structure Summand (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i j : Nat) (sum coeff : Array Fr) (s : State) : Prop where
  term : Term c l v p y es u i j sum coeff s
  image : Installed c s
  read : TotalRead s

def addEntry (c : Context) (s : State) := launch c .add (total s)
def addTrace (c : Context) (s : State) :=
  decodedEvents (code .total) s ++ trace c .add (total s)

variable (h : Summand c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] total

theorem Summand.pointers :
    sumArg s = (Accumulator.cell l v j).base ∧ tempArg s = (temp l v u).base := by
  rw [sumArg,tempArg,h.term.number,h.term.counters.2]
  refine ⟨Accumulator.slot_base _ _,?_⟩
  rw [Accumulator.base]
  change _ = l.work + 262184#64
  bv_omega

theorem Summand.ready :
    let t := total s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.pc = c.base + 1212#64 ∧
    t.readReg64 .x0 = (Accumulator.cell l v j).base ∧
    t.readReg64 .x1 = (temp l v u).base ∧
    t.readReg64 .x2 = (Sum.sumSlot u).base ∧
    t.readReg64 .x27 = BitVec.ofNat 64 i ∧ t.readReg64 .x28 = (Accumulator.area l v).base := by
  obtain ⟨keep,mem,pos,left,right,out,idx,buf⟩ := total_effect s h.read
  refine ⟨keep,mem,?_,left.trans h.pointers.1,right.trans h.pointers.2,?_,idx.trans h.term.counters.1,buf.trans h.term.counters.2⟩
  · rw [pos,h.term.pc,BitVec.add_assoc];rfl
  · rw [out,h.term.bank.sp];rfl

theorem Summand.path :
    Path c s (decodedEvents (code .total) s) (total s) := by
  have live := h.ready.1.2.2.2.2.2.2.2.2.2.trans h.term.live
  unfold total at live ⊢
  exact replay .total s h.term.pc h.image live

theorem Summand.site : Site c .add (total s) :=
  ⟨h.ready.2.2.1,Blocks.keep h.path h.image,h.ready.1.2.2.2.2.2.2.2.2.2.trans h.term.live⟩

theorem Summand.enter : Path c s (addTrace c s) (addEntry c s) :=
  h.path.append h.site.path

theorem Summand.paired (z : Summand c l v p y es w i j sum coeff t) (same : stack u = stack w) :
    addTrace c s = addTrace c t := by
  have sp := h.term.bank.sp.trans ((congrArg Stack.body same).trans z.term.bank.sp.symm)
  have eq := total_trace s t h.read z.read (h.term.pc.trans z.term.pc.symm) sp
  have back := h.site.paired z.site (h.ready.1.1.trans (sp.trans z.ready.1.1.symm))
  rw [addTrace,addTrace,eq,back]

#print axioms Summand.pointers
#print axioms Summand.ready
#print axioms Summand.path
#print axioms Summand.site
#print axioms Summand.enter
#print axioms Summand.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
