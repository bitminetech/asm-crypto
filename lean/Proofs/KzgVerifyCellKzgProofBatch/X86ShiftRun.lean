import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftEntry

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {y : Values} {p : Prefix} {i : Nat}

open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}
  {first other : Cpu} {prior log : Log}

structure Run (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u first : Cpu) (log : Log) (s : Cpu) : Prop where
  done : Done c l v p y u s
  path : Path c first log s
  steps : log.length = 1 + length v.commitments.size
  keep : Arrays.Keep first s
  outside : BatchInverse.Outside (Shifts.area l v) (byteView first.mem) (byteView s.mem)

theorem Entry.finish (h : Entry c l v p y u s) (r : Loop c l v p y u (init s) log t) :
    Run c l v p y u s (Native.eventsFor (code .init) s ++ log) t := by
  obtain ⟨keep,_,_,mem⟩ := init_effect s h.live
  refine ⟨r.done,h.path.append r.path,?_,keep.trans r.keep,?_⟩
  · rw [List.length_append,r.steps]
    rfl
  · have frame := r.outside
    rw [mem] at frame
    exact frame

theorem Entry.paired (h : Entry c l v p y u s) (g : Entry c l v p y w t)
    (ok : Values.Valid v cs es ps y) (same : stack u = stack w)
    (one : Supply c l v p y u (init s)) (two : Supply c l v p y w (init t)) :
    ∃ log f z, Run c l v p y u s log f ∧ Run c l v p y w t log z := by
  obtain ⟨_,_,_,left,right,_⟩ := one.paired two ok same h.first g.first
  have trace := init_trace s t (h.pc.trans g.pc.symm)
  have result := g.finish right
  rw [← trace] at result
  exact ⟨_,_,_,h.finish left,result⟩

#print axioms Entry.finish
#print axioms Entry.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
