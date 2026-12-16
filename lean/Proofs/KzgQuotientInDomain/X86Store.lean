import Proofs.KzgQuotientInDomain.X86CopyTrace

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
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
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord WriteWord)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.Kzg.BatchInverse (Stored)

variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {b : Region}

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b)
    (j : Nat) (hj : j < 4) : ReadWord c.auth (b.base + BitVec.ofNat 64 (8*j)) := by
  intro k hk
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.read _ (z.readable _ (caller_region_contains_offset _ z.valid _ (by rw [z.width];omega)))

theorem Ready.writable (h : Ready c s) (z : Block c.req c.frame b)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p ∨ c.req.writable p)
    (j : Nat) (hj : j < 4) : WriteWord c.auth (b.base + BitVec.ofNat 64 (8*j)) := by
  intro k hk
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.write _ (sub _ (caller_region_contains_offset _ z.valid _ (by rw [z.width];omega)))

def copyEvents (s : Cpu) := parentTrace copy s

structure Commit (c : Context) (s t : Cpu) (i : Nat) (es : List (Event)) : Prop where
  path : c.Path s es t
  result : Stored c.req.dest (view s) (view t) (residue (view s) (acc c.frame).base)
  after : AtIndex c t i (tickAt true)

def copyAt := site .add + 5

theorem copied_path (h : AtIndex c s i copyAt) :
    Copied s (execute copy s) ∧ c.Path s (copyEvents s) (execute copy s) := by
  have r := h.running
  have a := r.active.ready
  have l := a.layout
  have ok := copy_effect s r.live
  refine ⟨ok,Walk.main (fragment_replay (fragments c.adx).copyOK h.pc a.code a.rights
    (block_grants s _ r.live ?_ ?_) ok.live)⟩
  · rw [r.regs.stack]
    have atAcc : (layoutAt c.entry).low + 40#64 = (acc c.frame).base := rfl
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
    ⟨(ok.stable .rsp (by decide)).trans r.regs.stack,
      (ok.stable .rbx (by decide)).trans r.regs.dest,
      (ok.stable .rbp (by decide)).trans r.regs.point,
      (ok.stable .r12 (by decide)).trans r.regs.poly,
      (ok.stable .r13 (by decide)).trans r.regs.value,
      (ok.stable .r14 (by decide)).trans r.regs.roots,
      (ok.stable .r15 (by decide)).trans r.regs.factors⟩
  refine ⟨path,result,⟨⟨active,saved,ok.live,r.mulCode,r.target,r.resume⟩,?_,?_⟩⟩
  · rw [ok.pc,h.pc,BitVec.add_assoc];rfl
  · exact (index_copy a.ready.layout r.regs saved result.frame).trans h.indexEq

theorem commit_pair (h : AtIndex c s i copyAt) (g : AtIndex d t i copyAt) (same : Public c d) :
    ∃ u v es, Commit c s u i es ∧ Commit d t v i es ∧ es.length ≤ 8 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp :=
    h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  have out : s.regs.get .rbx = t.regs.get .rbx :=
    h.running.regs.dest.trans ((congrArg Request.result same.req).trans g.running.regs.dest.symm)
  have e : copyEvents s = copyEvents t := by
    exact (SameCopy.mk h.running.live g.running.live pc sp out).block
  exact ⟨_,_,_,commit h,by rw [e];exact commit g,(block_length s).le⟩

end Crypto.Kzg.QuotientInDomain.X86_64
