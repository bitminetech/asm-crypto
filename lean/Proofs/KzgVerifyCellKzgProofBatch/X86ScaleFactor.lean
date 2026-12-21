import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleTick

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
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

structure Factor (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  tick : Tick c l v p y es u i s
  rights : Grants c .mul s
  target : canonical (CellRoutine.target (call c.adx .mul) c.base) = true
  push : PermittedAccesses c.auth (mulArgs s) (Calls.call (call c.adx .mul)) (Calls.callPush (mulArgs s))

def mulEntry (c : Context) (s : Cpu) := launch c .mul (mulArgs s)
def mulTrace (c : Context) (s : Cpu) :=
  Native.eventsFor (code .mul) s ++ trace c .mul (mulArgs s)

variable (h : Factor c l v p y es u i s)
include h
attribute [local irreducible] mulArgs

theorem Factor.pointers :
    powerAddr s = (Powers.cell l v i).base ∧ resultAddr s = (Scaling.cell l v i).base := by
  have pw : (byteView s.mem).read64 ((stack u).body + 40#64) = (Columns.area l v 5).base :=
    h.tick.bank.columns 5
  have dst : (byteView s.mem).read64 ((stack u).body + 64#64) = (Columns.area l v 8).base :=
    h.tick.bank.columns 8
  rw [powerAddr,resultAddr,h.tick.index,h.tick.bank.sp,byteView_read64,byteView_read64,pw,dst,
    ← Powers.base,Powers.shifted]
  exact ⟨rfl,Scaling.base l v i⟩

theorem Factor.ready :
    let t := mulArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = c.base + 1746#64 ∧
    t.regs.get .rdi = (Powers.cell l v i).base ∧
    t.regs.get .rsi = (Accumulator.temporary l v).base ∧
    t.regs.get .rdx = (Scaling.cell l v i).base := by
  obtain ⟨keep,mem,pos,left,right,out⟩ := mulArgs_effect s h.tick.live
  refine ⟨keep,mem,?_,left.trans h.pointers.1,?_,out.trans h.pointers.2⟩
  · rw [pos,h.tick.pc,BitVec.add_assoc];rfl
  · rw [right,h.tick.bank.work,Scaling.temp_base];rfl

theorem Factor.path :
    Path c s (Native.eventsFor (code .mul) s) (mulArgs s) := by
  unfold mulArgs
  exact replay .mul s h.tick.pc h.tick.image h.rights

theorem Factor.site : Site c .mul (mulArgs s) :=
  ⟨h.ready.2.2.1,h.path.keeps_code c.text h.tick.image,h.ready.1.2.2.2.2.2.2.2.trans h.tick.live,h.target,h.push⟩

theorem Factor.enter : Path c s (mulTrace c s) (mulEntry c s) :=
  h.path.append h.site.path

theorem Factor.paired (z : Factor c l v p y es w i t) (same : stack u = stack w) :
    mulTrace c s = mulTrace c t := by
  have sp := h.tick.bank.sp.trans ((congrArg Stack.body same).trans z.tick.bank.sp.symm)
  have eq := mulArgs_trace s t h.tick.live z.tick.live (h.tick.pc.trans z.tick.pc.symm) sp
  have back := h.site.paired z.site (h.ready.1.1.trans (sp.trans z.ready.1.1.symm))
  rw [mulTrace,mulTrace,eq,back]

#print axioms Factor.pointers
#print axioms Factor.ready
#print axioms Factor.path
#print axioms Factor.site
#print axioms Factor.enter
#print axioms Factor.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
