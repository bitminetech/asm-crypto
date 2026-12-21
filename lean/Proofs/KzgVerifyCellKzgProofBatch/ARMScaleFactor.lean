import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleTick

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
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

structure Factor (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i : Nat) (s : State) : Prop where
  tick : Tick c l v p y es u i s
  read : MulRead s

def mulEntry (c : Context) (s : State) := launch c .mul (mulArgs s)
def mulTrace (c : Context) (s : State) :=
  decodedEvents (code .mul) s ++ trace c .mul (mulArgs s)

variable (h : Factor c l v p y es u i s)
include h
attribute [local irreducible] mulArgs

theorem Factor.pointers :
    powerAddr s = (Powers.cell l v i).base ∧ resultAddr s = (Scaling.cell l v i).base := by
  have pw : s.mem.read64 ((stack u).body + 40#64) = (Columns.area l v 5).base :=
    h.tick.bank.columns 5
  have dst : s.mem.read64 ((stack u).body + 64#64) = (Columns.area l v 8).base :=
    h.tick.bank.columns 8
  rw [powerAddr,resultAddr,h.tick.index,h.tick.bank.sp,pw,dst,
    ← Powers.base,Powers.shifted]
  exact ⟨rfl,Scaling.base l v i⟩

theorem Factor.ready :
    let t := mulArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.pc = c.base + 1400#64 ∧
    t.readReg64 .x0 = (Powers.cell l v i).base ∧
    t.readReg64 .x1 = (Accumulator.temporary l v).base ∧
    t.readReg64 .x2 = (Scaling.cell l v i).base ∧
    t.readReg64 .x27 = BitVec.ofNat 64 i ∧ t.readReg64 .x28 = (Accumulator.temporary l v).base := by
  obtain ⟨keep,mem,pos,left,right,out,idx,buf⟩ := mulArgs_effect s h.read
  refine ⟨keep,mem,?_,left.trans h.pointers.1,right.trans h.tick.ptr,out.trans h.pointers.2,idx.trans h.tick.index,buf.trans h.tick.ptr⟩
  · rw [pos,h.tick.pc,BitVec.add_assoc];rfl

theorem Factor.path :
    Path c s (decodedEvents (code .mul) s) (mulArgs s) := by
  have live := h.ready.1.2.2.2.2.2.2.2.2.2.trans h.tick.live
  unfold mulArgs at live ⊢
  exact replay .mul s h.tick.pc h.tick.image live

theorem Factor.site : Site c .mul (mulArgs s) :=
  ⟨h.ready.2.2.1,Blocks.keep h.path h.tick.image,h.ready.1.2.2.2.2.2.2.2.2.2.trans h.tick.live⟩

theorem Factor.enter : Path c s (mulTrace c s) (mulEntry c s) :=
  h.path.append h.site.path

theorem Factor.paired (z : Factor c l v p y es w i t) (same : stack u = stack w) :
    mulTrace c s = mulTrace c t := by
  have sp := h.tick.bank.sp.trans ((congrArg Stack.body same).trans z.tick.bank.sp.symm)
  have eq := mulArgs_trace s t h.read z.read (h.tick.pc.trans z.tick.pc.symm) sp
  have back := h.site.paired z.site (h.ready.1.1.trans (sp.trans z.ready.1.1.symm))
  rw [mulTrace,mulTrace,eq,back]

#print axioms Factor.pointers
#print axioms Factor.ready
#print axioms Factor.path
#print axioms Factor.site
#print axioms Factor.enter
#print axioms Factor.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
