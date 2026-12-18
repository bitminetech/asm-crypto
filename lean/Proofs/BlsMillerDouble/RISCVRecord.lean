import Proofs.BlsMillerDouble.RISCVBody

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsMiller (Layout)
open Crypto.BlsG2Double.RISCV64 (testArgs testCycle)

variable {start other s t : CPU} {own : Nat} {l : Layout} {flag : Bool} {es fs : Trace}

def extra : Bool → Nat
  | true => 0
  | false => lengthOf remainingSites + (copyArgs.length + 12 * copyCycle.length)

def bodyCount (flag : Bool) : Nat :=
  lengthOf firstSites + (testArgs.length + 12 * testCycle.length + 1) + extra flag

theorem TailTrace.count (a : TailTrace start l own s flag es) : es.length = extra flag := by
  cases a with
  | skip => rfl
  | finite w _ => rw [List.length_append,(sequence_of w).count,z_length,extra]

theorem Record.count (a : Record start l own s flag es) : es.length = bodyCount flag := by
  obtain ⟨mid,front,tail,w,_,back,rfl⟩ := a.phases
  rw [List.length_append,List.length_append,(sequence_of w).count,scan_length,back.count,bodyCount]

theorem TailTrace.public (pc : start.pc = other.pc) (a : TailTrace start l own s flag es)
    (b : TailTrace other l own t flag fs) : es = fs := by
  cases a with
  | skip => cases b; rfl
  | finite w ready =>
    cases b with
    | finite v next => exact congrArg₂ List.append (walk_public pc w v) (z_public ready next pc)

theorem Record.public (pc : start.pc = other.pc) (a : Record start l own s flag es)
    (b : Record other l own t flag fs) : es = fs := by
  obtain ⟨mid,front,tail,w,x,back,rfl⟩ := a.phases
  obtain ⟨mid',front',tail',v,y,back',rfl⟩ := b.phases
  have here : mid.pc = mid'.pc := by rw [x.pc,y.pc,pc]
  have base := x.pointers.point.trans y.pointers.point.symm
  exact congrArg₂ List.append
    (congrArg₂ List.append (walk_public pc w v) (scan_events_public here base))
    (back.public pc back')

#print axioms TailTrace.count
#print axioms Record.count
#print axioms TailTrace.public
#print axioms Record.public

end Crypto.BlsMillerDouble.RISCV64
