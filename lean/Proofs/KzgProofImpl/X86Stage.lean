import Proofs.KzgProofImpl.X86Push
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)

theorem Running.grant_length (h : Running c s) : WriteWord c.auth c.req.length.base := by
  have r := h.active.ready
  have l := r.layout.valid
  intro i hi
  exact r.write _ (.inr (.inl (l.length_inside _ (caller_region_contains_offset _ l.length i (by change i < 8;omega)))))

theorem Running.grant_arena (h : Running c s) : WriteWord c.auth c.req.arena.base := by
  have r := h.active.ready
  have l := r.layout.valid
  intro i hi
  exact r.write _ (.inr (.inl (l.arena_inside _ (caller_region_contains_offset _ l.arena i (by change i < 168232;omega)))))

structure Staged (c : Context) (k : Edge) (s u : Cpu) (m : Arm64.Memory) : Prop where
  regs : Registers c.entry u
  pc : u.rip = c.base + BitVec.ofNat 64 (Edge.site k)
  live : u.ms = none
  mem : view u = m
  same : Preserved c.req c.frame (view s) (view u)

theorem Running.header_stage (h : Running c s) (init : Initialized c.entry s) (p : s.rip = c.base + 48#64) :
    Staged c .evaluate s (execute header s) (reserve c.req (view s)) := by
  have cap := h.grant_length
  have hd : s.regs.get .rdx = c.req.length.base := init.third
  rw [← hd] at cap
  have e := header_effect s h.live
  have mem : view (execute header s) = reserve c.req (view s) := by
    unfold view
    rw [e.2.2.2.2.2.1,Crypto.X86_64.byteView_write64,hd]
    rfl
  refine ⟨⟨e.2.2.2.2.2.2.1.trans h.regs.stack,
    e.2.2.2.2.2.2.2.2.1.trans h.regs.settings,
    e.2.2.2.2.2.2.2.2.2.1.trans h.regs.poly,
    e.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.z,
    e.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.work,
    e.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.proof,
    e.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h.regs.y⟩,
    ?_,e.2.2.2.2.2.2.2.1,mem,?_⟩
  · rw [e.2.2.2.2.1,p,BitVec.add_assoc];rfl
  · rw [mem]
    have l := h.active.ready.layout
    exact (reserve_frame l.valid _).keep l fun p hp => .inl (l.valid.space_inside p hp)

theorem Running.domainArgs_stage (h : Running c s) (p : s.rip = c.base + 60#64) :
    Staged c .domain s (execute domainArgs s) (view s) := by
  have e := domainArgs_effect s h.live
  have mem : view (execute domainArgs s) = view s := by
    unfold view
    rw [e.2.2.1]
  refine ⟨⟨e.2.2.2.1.trans h.regs.stack,
    e.2.2.2.2.2.1.trans h.regs.settings,
    e.2.2.2.2.2.2.1.trans h.regs.poly,
    e.2.2.2.2.2.2.2.1.trans h.regs.z,
    e.2.2.2.2.2.2.2.2.1.trans h.regs.work,
    e.2.2.2.2.2.2.2.2.2.1.trans h.regs.proof,
    e.2.2.2.2.2.2.2.2.2.2.trans h.regs.y⟩,
    ?_,e.2.2.2.2.1,mem,?_⟩
  · rw [e.2.1,p,BitVec.add_assoc];rfl
  · rw [mem]
    have l := h.active.ready.layout
    exact Preserved.same rfl

theorem Running.hitArgs_stage (h : Running c s) (p : s.rip = c.base + 242#64) :
    Staged c .hit s (execute hitArgs s) (reserve c.req (view s)) := by
  have cap := h.grant_length
  change WriteWord c.auth ((c.entry.regs.get .rcx) + 655360#64) at cap
  have wk : s.regs.get .r13 = c.entry.regs.get .rcx := h.regs.work
  rw [← wk] at cap
  have e := hitArgs_effect s h.live
  have mem : view (execute hitArgs s) = reserve c.req (view s) := by
    unfold view
    rw [e.2.2.2.2.2.2.1,Crypto.X86_64.byteView_write64,wk]
    rfl
  refine ⟨⟨e.2.2.2.2.2.2.2.1.trans h.regs.stack,
    e.2.2.2.2.2.2.2.2.2.1.trans h.regs.settings,
    e.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.poly,
    e.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.z,
    e.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.work,
    e.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.proof,
    e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h.regs.y⟩,
    ?_,e.2.2.2.2.2.2.2.2.1,mem,?_⟩
  · rw [e.2.2.2.2.2.1,p,BitVec.add_assoc];rfl
  · rw [mem]
    have l := h.active.ready.layout
    exact (reserve_frame l.valid _).keep l fun p hp => .inl (l.valid.space_inside p hp)

theorem Running.linearArgs_stage (h : Running c s) (p : s.rip = c.base + 351#64) :
    Staged c .linear s (execute linearArgs s) (mark c.req (view s)) := by
  have cap := h.grant_length
  change WriteWord c.auth ((c.entry.regs.get .rcx) + 655360#64) at cap
  have wk : s.regs.get .r13 = c.entry.regs.get .rcx := h.regs.work
  rw [← wk] at cap
  have more := h.grant_arena
  change WriteWord c.auth (c.entry.regs.get .rcx + 655368#64) at more
  rw [← wk] at more
  have e := linearArgs_effect s h.live
  have mem : view (execute linearArgs s) = mark c.req (view s) := by
    unfold view
    rw [e.2.2.2.2.2.2.1,Crypto.X86_64.byteView_write64,Crypto.X86_64.byteView_write64,wk]
    rfl
  refine ⟨⟨e.2.2.2.2.2.2.2.1.trans h.regs.stack,
    e.2.2.2.2.2.2.2.2.2.1.trans h.regs.settings,
    e.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.poly,
    e.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.z,
    e.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.work,
    e.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.proof,
    e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h.regs.y⟩,
    ?_,e.2.2.2.2.2.2.2.2.1,mem,?_⟩
  · rw [e.2.2.2.2.2.1,p,BitVec.add_assoc];rfl
  · rw [mem]
    have l := h.active.ready.layout
    exact (mark_frame l.valid _).keep l fun p a => .inl
      (a.elim (l.valid.length_inside p) (l.valid.arena_inside p))


end Crypto.Kzg.ProofImpl.X86_64
