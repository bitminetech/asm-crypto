import Proofs.BlsPairingCheck.ARMRoute

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

def Route.shape (r : Route) (pc sp dest : Word) : Trace :=
  let step := fun (a b : Word) => (⟨a,b,sp,sp,[]⟩ : Crypto.ARM64.Imported.InstructionObservation)
  match r with
  | .consume => [step pc (pc+4#64),step (pc+4#64) (pc+4#64+4#64),step (pc+4#64+4#64) dest]
  | .filled | .restart => [step pc (pc+4#64),step (pc+4#64) dest]
  | _ => [step pc dest]

theorem Route.form (r : Route) (s : State) (p : Preserved s (runDecoded r.ops s)) :
    r.trace s = r.shape s.pc s.sp (runDecoded r.ops s).pc := by
  have fixed := p.stack
  cases r <;> simp only [trace,shape,ops,advance,bump,reset,full,List.cons_append,List.nil_append,
    decodedEvents,runDecoded,instructionObservation,dataAccesses] at fixed ⊢
  all_goals rw [fixed]
  all_goals rfl

theorem Route.public (r : Route) (pc : s.pc = t.pc)
    (sp : s.sp = t.sp)
    (a : Preserved s (runDecoded r.ops s)) (b : Preserved t (runDecoded r.ops t))
    (dest : (runDecoded r.ops s).pc = (runDecoded r.ops t).pc) :
    r.trace s = r.trace t := by
  rw [r.form s a,r.form t b,pc,sp,dest]

structure Routed (l : Layout) (base : Word) (j m d endAt : Nat)
    (s t : Arm64.State) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l j m d t
  pc : t.pc = base + BitVec.ofNat 64 endAt

structure Across (start : Arm64.State) (l : Layout) (j m d endAt : Nat)
    (s : Arm64.State) (es : Trace) (t : Arm64.State) : Prop extends Motion start l s es t where
  same : memory t = memory s
  cursor : Cursor start l endAt j m d t

variable {j m d endAt : Nat} {r : Route}

theorem Cursor.route (h : Cursor start l r.offset i n k s)
    (v : Routed l start.pc j m d endAt s (runDecoded r.ops s)) :
    Across start l j m d endAt s (r.trace s) (runDecoded r.ops s) := by
  have run := r.path h.active h.pc v.fixed
  have imp : Impact l (stack start) (memory s) (memory (runDecoded r.ops s)) := by
    rw [v.same]
    exact .refl _ _ _
  have motion : Motion start l s (r.trace s) (runDecoded r.ops s) :=
    ⟨run,h.active.advance run v.fixed imp.keeps,v.fixed,imp⟩
  exact ⟨motion,v.same,h.advance motion v.pc v.ptrs⟩

theorem Cursor.pair_route (h : Related start other) (a : Cursor start l r.offset i n k s)
    (b : Cursor other l r.offset i n k t)
    (p : Routed l start.pc j m d endAt s (runDecoded r.ops s))
    (q : Routed l other.pc j m d endAt t (runDecoded r.ops t)) :
    ∃ u z es, es.length ≤ 3 ∧ Across start l j m d endAt s es u ∧
      Across other l j m d endAt t es z := by
  have eq := Cursor.common h a b
  have dest := p.pc.trans ((congrArg (fun base => base + BitVec.ofNat 64 endAt) h.pc).trans q.pc.symm)
  have same := r.public eq.1 eq.2 p.fixed q.fixed dest
  have right := Cursor.route (r := r) b q
  rw [← same] at right
  exact ⟨_,_,_,r.limit s,Cursor.route (r := r) a p,right⟩

#print axioms Route.form
#print axioms Route.public
#print axioms Cursor.route
#print axioms Cursor.pair_route

end Crypto.BlsPairingCheck.ARM64
