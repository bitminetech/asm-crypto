import Proofs.KzgVerifyCellKzgProofBatch.ARMResetStart

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Table (Prefix)
open Accumulator (area)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values}
  {s t u w : State} {log : Events}

def budget := 4 + 3 * 128

structure Range (c : Context) (l : Layout) (v : Input) (s : State) (log : Events) (t : State) : Prop where
  path : Path c s log t
  steps : log.length = budget
  keep : Arrays.Keep s t
  clear : Totals.Clear (area l v).base 2048 s.mem t.mem
  pc : t.pc = c.base + 1124#64
  image : Installed c t
  live : t.status = .Running
  sum : t.readReg64 .x28 = (area l v).base

attribute [local irreducible] setup

theorem Start.range (h : Start c l v p y u s)
    (r : Result c (area l v).base 128 (setup s) log t) :
    Range c l v s (decodedEvents (code .setup) s ++ log) t := by
  have path := h.path.append r.path
  obtain ⟨keep,mem,_,_,sum,_⟩ := setup_effect s
  refine ⟨path,?_,keep.trans r.keep,?_,r.pc,Blocks.keep path h.prior.image,r.live,?_⟩
  · rw [List.length_append,r.length]
    rfl
  · have cleared := r.data
    rw [mem] at cleared
    exact cleared
  · rw [r.sum,sum,h.prior.bank.work,Accumulator.base]; rfl

theorem Start.paired (h : Start c l v p y u s) (g : Start c l v p y w t)
    (same : stack u = stack w) :
    ∃ log m k, Range c l v s log m ∧ Range c l v t log k := by
  have sp := h.prior.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.prior.bank.sp.symm)
  have eq := setup_trace s t (h.prior.pc.trans g.prior.pc.symm) sp
  obtain ⟨log,m,k,first,second⟩ := h.cursor.paired g.cursor h.grants g.grants
    ((setup_effect s).1.1.trans (sp.trans (setup_effect t).1.1.symm))
  refine ⟨_,m,k,h.range first,?_⟩
  rw [eq]
  exact g.range second

open Crypto.BlsMillerLoop (Unchanged Stack)

theorem Range.bank (r : Range c l v s log t) (h : Clear.Bank l v p u s) : Clear.Bank l v p u t := by
  apply h.move r.keep
  have safe : Unchanged s.mem t.mem (stack u).localFrame := by
    intro q hit
    exact Accumulator.outside h.room r.clear q (fun bad => h.room.space.scratch q
      ⟨Stack.local_in h.room.space.room q hit,(Accumulator.usable h.room).inside q bad⟩)
  intro off small
  exact h.room.localWord safe off (by omega)

#print axioms Start.range
#print axioms Start.paired
#print axioms Range.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Reset
