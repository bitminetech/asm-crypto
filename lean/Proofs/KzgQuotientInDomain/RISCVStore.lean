import Proofs.KzgQuotientInDomain.RISCVCopyTrace

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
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

open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.Kzg.BatchInverse (Stored)

variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {b : Region}

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b)
    (j : Nat) (hj : j < 4) :
    (Access.read (b.base + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true := by
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_read _ _ z.valid (fun p hit => h.read p (z.readable p hit)) (8*j) 8 (by rw [z.width];omega)⟩
  have := z.aligned
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Ready.writable (h : Ready c s) (z : Block c.req c.frame b)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p ∨ c.req.writable p)
    (j : Nat) (hj : j < 4) :
    (Access.write (b.base + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true := by
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_write _ _ z.valid (fun p hit => h.write p (sub p hit)) (8*j) 8 (by rw [z.width];omega)⟩
  have := z.aligned
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def copyEvents (s : CPU) := observations copy s

structure Commit (c : Context) (s t : CPU) (i : Nat) (es : List (List Access)) : Prop where
  path : c.Path s es t
  result : Stored c.req.dest (view s) (view t) (residue (view s) (acc c.frame).base)
  after : AtIndex c t i (tickAt true)

def copyAt := site .add + 4

theorem copied_path (h : AtIndex c s i copyAt) :
    Copied s (execute copy s) ∧ c.Path s (copyEvents s) (execute copy s) := by
  have r := h.running
  have a := r.active.ready
  have l := a.layout
  refine ⟨copy_effect s,embed_main (fragment_replay (fragment _ _ _ fragments.copyOK)
    h.pc a.main a.exec (block_grants s ?_ ?_))⟩
  · rw [r.regs.stack]
    have atAcc : (layoutAt c.entry).low + 32#64 = (acc c.frame).base := rfl
    rw [atAcc]
    exact a.readable l.accumulator.toBlock
  · rw [r.regs.dest]
    have atDest : (request c.entry).result = c.req.dest.base := rfl
    rw [atDest]
    exact a.writable l.result.toBlock fun _ hp => .inr (.inr hp)

theorem commit (h : AtIndex c s i copyAt) : Commit c s (execute copy s) i (copyEvents s) := by
  obtain ⟨ok,path⟩ := copied_path h
  have r := h.running
  have a := r.active
  have result := ok.stored r.regs a.ready.layout
  have active := a.output path result.frame
  have saved : Registers c.entry (execute copy s) :=
    ⟨(ok.stable 2#5 (by decide)).trans r.regs.stack,
      (ok.stable 9#5 (by decide)).trans r.regs.dest,
      (ok.stable 18#5 (by decide)).trans r.regs.point,
      (ok.stable 19#5 (by decide)).trans r.regs.poly,
      (ok.stable 20#5 (by decide)).trans r.regs.value,
      (ok.stable 21#5 (by decide)).trans r.regs.roots,
      (ok.stable 22#5 (by decide)).trans r.regs.factors,
      (ok.stable 23#5 (by decide)).trans r.regs.inverse⟩
  refine ⟨path,result,⟨⟨active,saved⟩,?_,?_⟩⟩
  · rw [ok.pc,h.pc,BitVec.add_assoc];rfl
  · exact (ok.stable 24#5 (by decide)).trans h.indexEq

theorem commit_pair (h : AtIndex c s i copyAt) (g : AtIndex d t i copyAt) (same : Public c d) :
    ∃ u v es, Commit c s u i es ∧ Commit d t v i es ∧ es.length ≤ 8 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have sp : s.reg 2#5 = t.reg 2#5 :=
    h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  have out : s.reg 9#5 = t.reg 9#5 :=
    h.running.regs.dest.trans ((congrArg Request.result same.req).trans g.running.regs.dest.symm)
  have e : copyEvents s = copyEvents t := by
    exact block_public s t pc sp out
  exact ⟨_,_,_,commit h,by rw [e];exact commit g,(block_length s).le⟩

end Crypto.Kzg.QuotientInDomain.RISCV64
