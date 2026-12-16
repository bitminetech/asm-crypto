import Proofs.KzgEvaluate.ARMInspect
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

def inspectEvents (s : State) := decodedEvents compare s
def scanChoice (b : Bool) : Nat := if b then 140 else 172
def matched (s : State) := unequalBits s == 0#64

structure Inspected (c : Context) (s t : State) (i : Nat) (b : Bool) (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  stable : view t = view s
  after : AtIndex c t i (scanChoice b)
  test : b = true ↔ matchAt c.req (view s) i

theorem AtIndex.root (h : AtIndex c s i scanAt) : rootAddr s = (slot c.req.roots i).base := by
  rw [rootAddr,h.indexEq,h.running.regs.roots,scaled]
  simp only [slot,Request.roots,Crypto.HMACSHA256.regionSlice,Request.scratch,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]

theorem AtIndex.matching (h : AtIndex c s i scanAt) :
    matched s = true ↔ matchAt c.req (view s) i := by
  rw [matched,beq_iff_eq,unequalBits,h.root,h.running.regs.point,differences_zero]
  rfl

theorem AtIndex.access (h : AtIndex c s i scanAt) (hi : i < 4096) :
    ReadBlock s.mem (rootAddr s) ∧ ReadBlock s.mem (s.readReg64 .x21) := by
  rw [h.root,h.running.regs.point]
  have ready := h.running.active.ready
  exact ⟨ready.readable (ready.layout.root hi),ready.readable (b := c.req.point) (ready.layout.inputs hi).1⟩

theorem inspect_checked (h : AtIndex c s i scanAt) (hi : i < 4096) :
    Inspected c s (inspected s) i (matched s) (inspectEvents s) := by
  have a := h.running.active.ready
  have r := h.running.regs
  obtain ⟨root,point⟩ := h.access hi
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,idx,mem,sp,live,pc⟩ := inspect_data s root point
  have ok := live.trans h.running.live
  have path : c.Path s (inspectEvents s) (inspected s) := segment fragments.compareOK h.pc a.code ok
  have regs : Registers c.entry (inspected s) := ⟨sp.trans r.stack,a₀.trans r.dest,a₂.trans r.point,
    a₁.trans r.poly,a₃.trans r.roots,a₄.trans r.factors,a₅.trans r.inverse⟩
  refine ⟨path,mem,⟨⟨h.running.active.same path mem,regs,ok,h.running.mulCode⟩,?_,idx.trans h.indexEq⟩,h.matching⟩
  rw [pc,h.pc,BitVec.add_assoc,scanChoice,matched]
  simp only [beq_iff_eq]
  split <;> rfl

theorem inspect_pair (h : AtIndex c s i scanAt) (g : AtIndex d t i scanAt) (same : Public c d)
    (hi : i < 4096) (eq : matchAt c.req (view s) i ↔ matchAt d.req (view t) i) :
    ∃ u v b es, Inspected c s u i b es ∧ Inspected d t v i b es ∧ es.length ≤ 30 := by
  have test : matched s = matched t := Bool.eq_iff_iff.mpr (h.matching.trans (eq.trans g.matching.symm))
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have z : s.readReg64 .x21 = t.readReg64 .x21 := h.running.regs.point.trans ((congrArg Request.z same.req).trans g.running.regs.point.symm)
  have addr : rootAddr s = rootAddr t := by rw [h.root,g.root,same.req]
  have pub : inspectEvents s = inspectEvents t ∧ (inspectEvents s).length ≤ 30 := by
    have sp := h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
    obtain ⟨l,r⟩ := h.access hi
    obtain ⟨m,n⟩ := g.access hi
    unfold matched at test
    rw [inspectEvents,inspectEvents,inspect_trace s l r,inspect_trace t m n,pc,addr,z,sp,test]
    exact ⟨rfl,by change 18 ≤ 30;decide⟩
  refine ⟨_,inspected t,_,_,inspect_checked h hi,?_,pub.2⟩
  rw [pub.1,test]
  exact inspect_checked g hi

end Crypto.Kzg.Evaluate.ARM64
