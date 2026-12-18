import Proofs.BlsMillerDouble.ARMBody

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.Poly1305 (Word)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.ARM64 (Trace)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
open Arm64 (State)

variable {start : Word} {s t : State} {own : Nat} {l : Layout} {flag : Bool} {es fs : Trace}

def extra : Bool → Nat
  | true => 0
  | false => lengthOf remainingSites + copyZ.length

def bodyCount (flag : Bool) : Nat :=
  lengthOf firstSites + scan.length + extra flag

theorem TailTrace.count (a : TailTrace start l own s flag es) : es.length = extra flag := by
  cases a with
  | skip => rfl
  | finite w _ => rw [List.length_append,(sequence_of w).count,zEvents,decodedEvents_length,extra]

theorem Record.count (a : Record start l own s flag es) : es.length = bodyCount flag := by
  obtain ⟨mid,front,tail,w,_,_,back,rfl⟩ := a.phases
  rw [List.length_append,List.length_append,(sequence_of w).count,scanEvents,decodedEvents_length,back.count,bodyCount]

theorem TailTrace.public (a : TailTrace start l own s flag es)
    (b : TailTrace start l own t flag fs) : es = fs := by
  cases a with
  | skip => cases b; rfl
  | finite w ready =>
    cases b with
    | finite v next => exact congrArg₂ List.append (walk_public w v) (z_public ready next)

theorem Record.public (a : Record start l own s flag es)
    (b : Record start l own t flag fs) : es = fs := by
  obtain ⟨mid,front,tail,w,x,r,back,rfl⟩ := a.phases
  obtain ⟨mid',front',tail',v,y,q,back',rfl⟩ := b.phases
  exact congrArg₂ List.append
    (congrArg₂ List.append (walk_public w v) (scan_events_public x y (r.trans q.symm)))
    (back.public back')

#print axioms TailTrace.count
#print axioms Record.count
#print axioms TailTrace.public
#print axioms Record.public

end Crypto.BlsMillerDouble.ARM64
