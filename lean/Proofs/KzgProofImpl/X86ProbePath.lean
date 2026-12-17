import Proofs.KzgProofImpl.X86Inspect
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

def inspectEvents (s : Cpu) := parentTrace probe s
abbrev scanAt := tickBack true
def scanChoice (b : Bool) : Nat := if b then 242 else startPC .scale
def matchAt (r : Request) (m : Arm64.Memory) (j : Nat) := residue m (slot r.denom j).base = 0
def matched (s : Cpu) := denBits s == 0#64

structure Inspected (c : Context) (s t : Cpu) (i : Nat) (b : Bool) (es : List (Event)) : Prop where
  path : c.Path s es t
  stable : view t = view s
  after : AtIndex c t i (scanChoice b)
  extra : True
  test : b = true ↔ matchAt c.req (view s) i

theorem AtIndex.root (h : AtIndex c s i scanAt) : denominator s = (slot c.req.denom i).base := by
  rw [denominator,h.indexEq,h.running.regs.work,scaled]
  rw [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (32 * i)),← BitVec.add_assoc]
  rfl

theorem AtIndex.matching (h : AtIndex c s i scanAt) :
    matched s = true ↔ matchAt c.req (view s) i := by
  rw [matched,beq_iff_eq,denBits,h.root,BatchInverse.combined_zero]
  rfl

theorem AtIndex.access (h : AtIndex c s i scanAt) (hi : i < 4096) :
    ∀ j < 4, ReadWord c.auth (denominator s + BitVec.ofNat 64 (8*j)) := by
  rw [h.root]
  exact h.running.active.ready.readable (denBlock h.running.active.ready.layout hi)

theorem inspect_checked (h : AtIndex c s i scanAt) (hi : i < 4096) :
    Inspected c s (inspected s) i (matched s) (inspectEvents s) := by
  have a := h.running.active.ready
  have r := h.running.regs
  have root := h.access hi
  have grant : ReadWord c.auth (counter s) := by
    rw [r.counter_eq]
    have z := space a.layout
    intro j hj
    exact a.read _ (.inr (z.inside _ (Crypto.ARM64.Imported.caller_region_contains_offset _ z.valid j hj)))
  obtain ⟨mem,live,kept,pc⟩ := inspect_data s h.running.live (by
    rw [h.pc,BitVec.add_assoc]
    exact (a.rights.code 290 (by cases c.adx <;> decide +kernel)).1)
  have viewEq : view (inspected s) = view s := congrArg byteView mem
  have path : c.Path s (inspectEvents s) (inspected s) :=
    Walk.main (fragment_replay (fragments _).probeOK h.pc a.code a.rights
      (inspect_grants _ _ h.running.live grant root) live)
  have regs : Registers c.entry (inspected s) := by
    constructor <;> rw [kept _ (by decide) (by decide) (by decide)]
    all_goals first | exact r.stack | exact r.settings | exact r.z | exact r.poly | exact r.work | exact r.proof | exact r.y
  have idx : index (inspected s) = index s := by rw [index,index,mem,regs.counter_eq,r.counter_eq]
  refine ⟨path,viewEq,⟨⟨h.running.active.same path viewEq,regs,live,h.running.mulCode,h.running.target,h.running.resume⟩,?_,
    idx.trans h.indexEq⟩,trivial,h.matching⟩
  rw [pc,h.pc,BitVec.add_assoc,scanChoice,matched]
  simp only [beq_iff_eq]
  split <;> rfl

theorem inspect_pair (h : AtIndex c s i scanAt) (g : AtIndex d t i scanAt) (same : Public c d)
    (hi : i < 4096) (eq : matchAt c.req (view s) i ↔ matchAt d.req (view t) i) :
    ∃ u v b es, Inspected c s u i b es ∧ Inspected d t v i b es ∧ es.length ≤ 30 := by
  have test : matched s = matched t := Bool.eq_iff_iff.mpr (h.matching.trans (eq.trans g.matching.symm))
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have addr : denominator s = denominator t := by rw [h.root,g.root,same.req]
  have pub : inspectEvents s = inspectEvents t ∧ (inspectEvents s).length ≤ 30 := by
    exact inspect_public pc h.running.live g.running.live
      (h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)) addr
  refine ⟨_,inspected t,_,_,inspect_checked h hi,?_,pub.2⟩
  rw [pub.1,test]
  exact inspect_checked g hi

end Crypto.Kzg.ProofImpl.X86_64
