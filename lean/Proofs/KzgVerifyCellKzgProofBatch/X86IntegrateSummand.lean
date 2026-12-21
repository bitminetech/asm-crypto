import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateTerm

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

structure Summand (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i j : Nat) (sum coeff : Array Fr) (s : Cpu) : Prop where
  term : Term c l v p y es u i j sum coeff s
  image : Installed c s
  rights : Grants c .total s
  target : canonical (CellRoutine.target (call c.adx .add) c.base) = true
  push : PermittedAccesses c.auth (total s) (Calls.call (call c.adx .add)) (Calls.callPush (total s))

def addEntry (c : Context) (s : Cpu) := launch c .add (total s)
def addTrace (c : Context) (s : Cpu) :=
  Native.eventsFor (code .total) s ++ trace c .add (total s)

variable (h : Summand c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] total

theorem Summand.pointers :
    sumArg s = (Accumulator.cell l v j).base ∧ tempArg s = (temp l v u).base := by
  have work : s.regs.get .r15 = l.work + 8#64 := h.term.bank.work
  rw [sumArg,tempArg,h.term.number,h.term.bank.sp,work,← Accumulator.base]
  refine ⟨Accumulator.slot_base _ _,?_⟩
  rfl

theorem Summand.ready :
    let t := total s
    Arrays.Keep s t ∧ t.mem = s.mem.writeSize .q ((stack u).body + 120#64) (Accumulator.cell l v j).base ∧
    t.rip = c.base + 1473#64 ∧
    t.regs.get .rdi = (Accumulator.cell l v j).base ∧
    t.regs.get .rsi = (temp l v u).base ∧
    t.regs.get .rdx = (Sum.sumSlot u).base := by
  obtain ⟨keep,mem,pos,left,right,out⟩ := total_effect s h.term.live
  rw [h.pointers.1,h.term.bank.sp] at mem
  refine ⟨keep,mem,?_,left.trans h.pointers.1,right.trans h.pointers.2,?_⟩
  · rw [pos,h.term.pc,BitVec.add_assoc];rfl
  · rw [out,h.term.bank.sp];rfl

theorem Summand.path :
    Path c s (Native.eventsFor (code .total) s) (total s) := by
  unfold total
  exact replay .total s h.term.pc h.image h.rights

theorem Summand.site : Site c .add (total s) :=
  ⟨h.ready.2.2.1,h.path.keeps_code c.text h.image,h.ready.1.2.2.2.2.2.2.2.trans h.term.live,h.target,h.push⟩

theorem Summand.enter : Path c s (addTrace c s) (addEntry c s) :=
  h.path.append h.site.path

theorem Summand.paired (z : Summand c l v p y es w i j sum coeff t) (same : stack u = stack w) :
    addTrace c s = addTrace c t := by
  have sp := h.term.bank.sp.trans ((congrArg Stack.body same).trans z.term.bank.sp.symm)
  have eq := total_trace s t h.term.live z.term.live (h.term.pc.trans z.term.pc.symm) sp
  have back := h.site.paired z.site (h.ready.1.1.trans (sp.trans z.ready.1.1.symm))
  rw [addTrace,addTrace,eq,back]

#print axioms Summand.pointers
#print axioms Summand.ready
#print axioms Summand.path
#print axioms Summand.site
#print axioms Summand.enter
#print axioms Summand.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
