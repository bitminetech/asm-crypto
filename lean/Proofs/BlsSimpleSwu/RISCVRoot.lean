import Proofs.BlsSimpleSwu.RISCVRootAdmission

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Sqrt.RISCV64 (accepted instructionBound)
open Crypto.BlsG2Uncompress.RISCV64 (RootCall run_root_pair)

variable {base : Addr} {s t : CPU} {second : Bool}

def rootResult (origin current : CPU) :=
  squareRoot (read (layout origin) current.mem (.work 4))

structure Rooted (base : Addr) (origin before current : CPU) (second : Bool) : Prop extends
    LocalState base origin current ((rootSite second).offset + 4) where
  other : ∀ a, Operand.work 6 ≠ a → read (layout origin) current.mem a = read (layout origin) before.mem a
  root : ∀ y, rootResult origin before = some y → read (layout origin) current.mem (.work 6) = y
  status : current.reg 10#5 = if (rootResult origin before).isSome then 0#64 else 10#64

theorem root_input (c : Invocation base) (p : RootReady base c.cpu s second) :
    let e := entered (rootSite second) base s
    (readFp2 e.mem (e.reg 10#5)).bytes = element (read (layout c.cpu) s.mem (.work 4)) := by
  let e := entered (rootSite second) base s
  have src : e.reg 10#5 = (Operand.work 4).addr (layout c.cpu) :=
    congrArg Region.base (root_geometry p).src
  change (readFp2 e.mem (e.reg 10#5)).bytes = _
  rw [src,show e.mem = s.mem from (entered_effect (rootSite second) base s).memory,bytes_element]
  rfl

theorem lift_root (c : Invocation base) (p : RootReady base c.cpu s second)
    {ev : List (List Access)}
    (result : RootCall (sqrtAt base) (entered (rootSite second) base s) ev t) :
    Rooted base c.cpu s t second := by
  let entry := entered (rootSite second) base s
  have call := entered_effect (rootSite second) base s
  have geo := root_geometry p
  have exit : ChildExit entry t :=
    ⟨result.pc,result.anchors.stack,result.anchors.input,result.anchors.output,result.anchors.header⟩
  have kept (q : Addr) (off : ¬(layout c.cpu).child.Contains q)
      (away : ¬((Operand.work 6).region (layout c.cpu)).Contains q) :
      t.mem.cells q = s.mem.cells q := by
    refine (result.outside q ?_).trans (congrArg (fun m : Arm64.Memory => m.cells q) call.memory)
    rintro (spill | dst)
    · rw [geo.scratch] at spill; exact off (child_inside c 1424 (by decide) spill)
    · rw [geo.dst] at dst; exact away dst
  have stable := result.walk.stable
  refine ⟨p.toLocalState.advance (c := c) (exit.cursor p.cursor) ?_ ?_ ?_, ?_, ?_, ?_⟩
  · intro q; rw [stable.permissions,call.memory]
  · intro q n allowed; exact stable.keeps_read q n (by rw [call.memory]; exact allowed)
  · intro q outside
    exact kept q (fun m => outside (nonsaved c 0 1552 (by decide) m))
      (fun m => outside (nonsaved c 1552 880 (by decide) (work_member c 6 m)))
  · intro a ne; exact preserves_read (layout_valid c.toResources) ne kept
  · intro y success
    have res := result.value y (by rw [root_input c p]; exact success)
    have dst : entry.reg 11#5 = (Operand.work 6).addr (layout c.cpu) := congrArg Region.base geo.dst
    change (readFp2 t.mem (entry.reg 11#5)).bytes = element y at res
    rw [dst] at res
    apply values_element _ _ res
    unfold rootResult squareRoot BlsFp2Sqrt.reference at success
    obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp success
    exact encoded_reduced x
  · have status := result.status
    rw [root_input c p] at status
    exact status

theorem paired_root (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : RootReady base a.cpu s second) (hb : RootReady base b.cpu t second)
    (eq : read (layout a.cpu) s.mem (.work 4) = read (layout b.cpu) t.mem (.work 4)) :
    ∃ ev sa sb, ev.length ≤ 6 + instructionBound ∧
      Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
      Rooted base a.cpu s sa second ∧ Rooted base b.cpu t sb second := by
  obtain ⟨front,len,left,right⟩ := invoke_path a b (rootSite second) ha.toLocalState hb.toLocalState
  have publicArgs : BlsFp2Sqrt.RISCV64.Shared (rootResources a ha) (rootResources b hb) := by
    refine ⟨(congrArg Region.base (root_geometry ha).src).trans
      ((operand_same same (.work 4)).trans (congrArg Region.base (root_geometry hb).src).symm),
      (congrArg Region.base (root_geometry ha).dst).trans
      ((operand_same same (.work 6)).trans (congrArg Region.base (root_geometry hb).dst).symm),
      entered_stack (site := rootSite second) same ha.cursor hb.cursor,
      (entered_effect (rootSite second) base s).link.trans (entered_effect (rootSite second) base t).link.symm,?_⟩
    exact congrArg (fun x => (BlsFp2Sqrt.reference x).isSome)
      ((root_input a ha).trans ((congrArg element eq).trans (root_input b hb).symm))
  obtain ⟨ev,u,v,n,pa,pb⟩ := run_root_pair (rootResources a ha) (rootResources b hb) publicArgs
  refine ⟨_,u,v,?_,left.append ⟨.walk pa.walk,pa.fixed⟩,right.append ⟨.walk pb.walk,pb.fixed⟩,
    lift_root a ha pa,lift_root b hb pb⟩
  rw [List.length_append]
  exact Nat.add_le_add len n

#print axioms root_input
#print axioms lift_root
#print axioms paired_root

end Crypto.BlsSimpleSwu.RISCV64
