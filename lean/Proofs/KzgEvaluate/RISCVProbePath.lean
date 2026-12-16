import Proofs.KzgEvaluate.RISCVInspect
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)

def inspectEvents (s : CPU) := observations compare s
def scanChoice (b : Bool) : Nat := if b then 100 else 124
def matched (s : CPU) := unequalBits s == 0#64

structure Inspected (c : Context) (s t : CPU) (i : Nat) (b : Bool) (es : List (List Access)) : Prop where
  path : c.Path s es t
  stable : view t = view s
  after : AtIndex c t i (scanChoice b)
  test : b = true ↔ matchAt c.req (view s) i

theorem AtIndex.root (h : AtIndex c s i scanAt) : rootAddr s = (slot c.req.roots i).base := by
  rw [rootAddr,h.indexEq,h.running.regs.roots,scaled]
  simp only [slot,Request.roots,Crypto.HMACSHA256.regionSlice,Request.scratch,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
  exact BitVec.add_comm _ _

theorem AtIndex.matching (h : AtIndex c s i scanAt) :
    matched s = true ↔ matchAt c.req (view s) i := by
  rw [matched,beq_iff_eq,unequalBits,h.root,h.running.regs.point,differences_zero]
  rfl

theorem AtIndex.access (h : AtIndex c s i scanAt) (hi : i < 4096) :
    (∀ j < 4, (Access.read (rootAddr s + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) ∧
    (∀ j < 4, (Access.read (s.reg 19#5 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) := by
  rw [h.root,h.running.regs.point]
  have ready := h.running.active.ready
  exact ⟨ready.readable (ready.layout.root hi),ready.readable (b := c.req.point) (ready.layout.inputs hi).1⟩

theorem inspect_checked (h : AtIndex c s i scanAt) (hi : i < 4096) :
    Inspected c s (inspected s) i (matched s) (inspectEvents s) := by
  have a := h.running.active.ready
  have r := h.running.regs
  obtain ⟨root,point⟩ := h.access hi
  obtain ⟨mem,pc⟩ := inspect_data s
  have path : c.Path s (inspectEvents s) (inspected s) :=
    embed_main (fragment_replay (fragment _ _ _ fragments.compareOK) h.pc a.main a.exec (inspect_grants s root point))
  have regs : Registers c.entry (inspected s) := by
    constructor <;> rw [inspect_stable _ _ (by decide)]
    all_goals first | exact r.stack | exact r.dest | exact r.point | exact r.poly |
      exact r.roots | exact r.factors | exact r.inverse
  refine ⟨path,mem,⟨⟨h.running.active.same path mem,regs⟩,?_,
    (inspect_stable s 23#5 (by decide)).trans h.indexEq⟩,h.matching⟩
  rw [pc,h.pc,BitVec.add_assoc,scanChoice,matched]
  simp only [beq_iff_eq]
  split <;> rfl

theorem inspect_pair (h : AtIndex c s i scanAt) (g : AtIndex d t i scanAt) (same : Public c d)
    (hi : i < 4096) (eq : matchAt c.req (view s) i ↔ matchAt d.req (view t) i) :
    ∃ u v b es, Inspected c s u i b es ∧ Inspected d t v i b es ∧ es.length ≤ 30 := by
  have test : matched s = matched t := Bool.eq_iff_iff.mpr (h.matching.trans (eq.trans g.matching.symm))
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have z : s.reg 19#5 = t.reg 19#5 := h.running.regs.point.trans ((congrArg Request.z same.req).trans g.running.regs.point.symm)
  have addr : rootAddr s = rootAddr t := by rw [h.root,g.root,same.req]
  have pub : inspectEvents s = inspectEvents t ∧ (inspectEvents s).length ≤ 30 := by
    exact inspect_public s t pc z
      (h.running.regs.roots.trans ((congrArg Request.work same.req).trans g.running.regs.roots.symm))
      (h.indexEq.trans g.indexEq.symm)
  refine ⟨_,inspected t,_,_,inspect_checked h hi,?_,pub.2⟩
  rw [pub.1,test]
  exact inspect_checked g hi

end Crypto.Kzg.Evaluate.RISCV64
