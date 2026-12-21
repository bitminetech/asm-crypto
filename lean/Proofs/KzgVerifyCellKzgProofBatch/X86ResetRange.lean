import Proofs.KzgVerifyCellKzgProofBatch.X86ResetStart

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)
open private zero_rax from Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompare

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Table (Prefix)
open Accumulator (area)
open Clear (Path)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values}
  {s t u w : Cpu} {log : Events}

def budget := 3 + (2048 + 1)

structure Range (c : Context) (l : Layout) (v : Input) (s : Cpu) (log : Events) (t : Cpu) : Prop where
  path : Path c s log t
  steps : log.length = budget
  keep : Arrays.Keep s t
  clear : Totals.Clear (area l v).base 2048 (byteView s.mem) (byteView t.mem)
  pc : t.rip = c.base + 1313#64
  image : Installed c t
  live : t.ms = none

attribute [local irreducible] setup

theorem Start.range (h : Start c l v p y u s)
    (r : Result c (area l v).base 2048 (setup s) t) :
    Range c l v s (Native.eventsFor (code .setup) s ++ events c (area l v).base 2048) t := by
  have path := h.path.append r.path
  obtain ⟨keep,mem,_⟩ := setup_effect s h.prior.live
  refine ⟨path,?_,keep.trans r.keep,?_,r.pc,path.keeps_code c.text h.prior.image,r.live⟩
  · rw [List.length_append,length]
    rfl
  · have cleared := r.data
    rw [mem] at cleared
    exact cleared

theorem Start.paired (h : Start c l v p y u s) (g : Start c l v p y w t) :
    ∃ log m k, Range c l v s log m ∧ Range c l v t log k := by
  have eq := setup_trace s t h.prior.live g.prior.live (h.prior.pc.trans g.prior.pc.symm)
  obtain ⟨m,k,first,second,_⟩ := h.cursor.paired g.cursor
  refine ⟨_,m,k,h.range first,?_⟩
  rw [eq]
  exact g.range second

open Crypto.BlsMillerLoop (Unchanged Stack)

theorem Range.bank (r : Range c l v s log t) (h : Clear.Bank l v p u s) : Clear.Bank l v p u t := by
  apply h.move r.keep
  have safe : Unchanged (byteView s.mem) (byteView t.mem) (stack u).localFrame := by
    intro q hit
    exact Accumulator.outside h.room r.clear q (fun bad => h.room.space.scratch q
      ⟨Stack.local_in h.room.space.room q hit,(Accumulator.usable h.room).inside q bad⟩)
  intro off small
  exact h.room.localWord safe off (by omega)

#print axioms Start.range
#print axioms Start.paired
#print axioms Range.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
