import Proofs.KzgComputeCells.RISCVResult
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k off : Nat}
    {c : Invocation base s size} {env : Environment base s size} {m n : Machine} {es : Trace}
    {d : Invocation base t size} {alt : Environment base t size}

theorem Public.begin (same : Public s t size) (c : Invocation base s size) (d : Invocation base t size) :
    opening s = opening t := by
  have work : s.reg 11#5 = t.reg 11#5 := congrArg Buffers.work same.areas
  rw [opening,opening,first_trace,first_trace,c.pc,d.pc,same.stack,work]

theorem Public.exit (same : Public s t size)
    (p : Checked c env k es m u) (q : Checked d alt k es n v)
    (left : Restoring c u off) (right : Restoring d v off) :
    ∃ events x y, Done c env (k + 16) events x ∧ Done d alt (k + 16) events y := by
  obtain ⟨fx,_,x,runx⟩ :=
    left.intact.finish c env es.length left.resume left.site left.pc p.state (env.board.of_system p.system)
  obtain ⟨fy,_,y,runy⟩ :=
    right.intact.finish d alt es.length right.resume right.site right.pc q.state (alt.board.of_system q.system)
  have eq : fx = fy := by rw [runx.tracePublic,runy.tracePublic,same.stack]
  subst fy
  exact ⟨_,x,y,left.complete p runx,right.complete q runy⟩

#print axioms Public.exit

end Crypto.Kzg.ComputeCells.RISCV64
