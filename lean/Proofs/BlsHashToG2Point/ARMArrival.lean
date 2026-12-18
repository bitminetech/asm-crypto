import Proofs.BlsHashToG2Point.ARMPositions
import Proofs.BlsHashToG2Point.ARMDispatch

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

theorem entered_fixed (site : CallSite) (s : State) :
    (entered site s).readReg64 .x18 = s.readReg64 .x18 ∧
    (entered site s).vregs = s.vregs ∧ (entered site s).fpsr = s.fpsr ∧
    (entered site s).tpidrEl0 = s.tpidrEl0 := by
  cases site <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem invoke_paired {base : Address} (site : CallSite) {s t : State}
    (ps : s.pc = base + BitVec.ofNat 64 site.start) (pt : t.pc = base + BitVec.ofNat 64 site.start)
    (ls : s.status = .Running) (lt : t.status = .Running) (stack : s.sp = t.sp)
    (is : (imageAt base .wrapper).CodeLoaded s.mem)
    (it : (imageAt base .wrapper).CodeLoaded t.mem) :
    ∃ events, events.length ≤ 4 ∧ LinkedExecution (imageAt base) s events (entered site s) ∧
      LinkedExecution (imageAt base) t events (entered site t) := by
  have p := invoke_segment site ps is ls
  have q := invoke_segment site pt it lt
  rw [invoke_observations site base s ps,stack] at p
  rw [invoke_observations site base t pt] at q
  exact ⟨_,by rw [invoke_events_length]; cases site <;> decide,p,q⟩

theorem entered_operands {l : Layout} {i : Phase} {t : Arm64.State} {s : Arm64.State} {base : Address}
    (live : 0 < i.remaining) (args : Entered (site i live) base s t)
    (work : s.readReg64 .x21 = l.work.base) (point : s.readReg64 .x22 = l.point) :
    i.Operands l (t.readReg64 .x0) (t.readReg64 .x1) (t.readReg64 .x2) := by
  rw [args.first,args.second,args.third]
  cases i <;> try exact False.elim ((Nat.lt_irrefl 0) live)
  all_goals
    simp only [site,CallSite.first,CallSite.second,CallSite.third,Phase.Operands,work]
    exact ⟨rfl,by first | rfl | exact ⟨rfl,rfl⟩ | exact ⟨rfl,point⟩⟩

#print axioms entered_fixed
#print axioms invoke_paired
#print axioms entered_operands

end Crypto.BlsHashToG2Point.ARM64.Stages
