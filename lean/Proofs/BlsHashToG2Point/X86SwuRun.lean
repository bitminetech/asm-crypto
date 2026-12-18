import Proofs.BlsHashToG2Point.X86SwuSetup
import Proofs.BlsSimpleSwu.X86Scope

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.MapCall

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState byteView)
open Crypto.BlsSimpleSwu.X86_64

variable {l : Layout} {k : Fin 2} {base : Val} {s t : Cpu} {fast : Bool} {ra rb : Authority}

structure Run (h : Setup l k fast base ra s) (log : List Event) (t : Cpu) : Prop where
  path : Path fast base ra s log t
  abi : SerialResult s t
  platform : platformState t = platformState s
  result : l.swu k (byteView s.mem) (byteView t.mem) (t.regs.get .rax)

theorem restore (h : Setup l k fast base ra s) {log : List Event}
    (path : Path fast base ra s log t) (result : SerialResult s t) : Run h log t := by
  have arg : BlsSimpleSwu.X86_64.parameter s =
      (BlsFp6Neg.readFp2 (byteView s.mem) (l.addr (.u k))).values := h.value_eq.trans h.data.symm
  refine ⟨path,result,path.platform,⟨?_,?_⟩,h.room.frame _ ?_⟩
  · rw [result.status,arg]
  · intro x hit
    have got := result.resultPoint x (by rw [arg]; exact hit)
    rw [pointValue,h.output_eq] at got
    exact got
  · intro p stk dst
    have eq := result.frame p stk (by rw [h.output_eq]; exact dst)
    change some (none,t.mem.read p) = some (none,s.mem.read p)
    rw [eq]

theorem pair (a : Setup l k fast base ra s) (b : Setup l k fast base rb t)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    ∃ u v log, log.length ≤ pairedBound fast ∧ Run a log u ∧ Run b log v := by
  obtain ⟨e,u,v,size,p,q,x,y⟩ := paired_serial (invoke a) (invoke b) (same a b sp link)
  exact ⟨u,v,e,size,restore a p x,restore b q y⟩

#print axioms restore
#print axioms pair

end Crypto.BlsHashToG2Point.X86_64.MapCall
