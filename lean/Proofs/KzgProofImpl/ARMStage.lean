import Proofs.KzgProofImpl.ARMPush
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

theorem Running.grant_length (h : Running c s) : s.mem.canWrite c.req.length.base 8 = true := by
  have r := h.active.ready
  have l := r.layout.valid
  have g := caller_region_write s.mem _ l.length
    (fun p pin => r.write p (.inr (.inl (l.length_inside p pin)))) 0 8 (by change 0 + 8 ≤ 8;decide)
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using g

theorem Running.grant_arena (h : Running c s) : s.mem.canWrite c.req.arena.base 8 = true := by
  have r := h.active.ready
  have l := r.layout.valid
  have g := caller_region_write s.mem _ l.arena
    (fun p pin => r.write p (.inr (.inl (l.arena_inside p pin)))) 0 8 (by change 0 + 8 ≤ 168232;decide)
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using g

structure Staged (c : Context) (k : Edge) (s u : State) (m : Arm64.Memory) : Prop where
  regs : Registers c.entry u
  pc : u.pc = c.base + BitVec.ofNat 64 (Edge.site k)
  live : u.status = .Running
  mem : view u = m
  same : Preserved c.req c.frame (view s) (view u)

theorem Running.header_stage (h : Running c s) (init : Initialized c.entry s) (p : s.pc = c.base + 68#64) :
    Staged c .evaluate s (runDecoded header s) (reserve c.req (view s)) := by
  have cap := h.grant_length
  have hd : s.readReg64 .x2 = c.req.length.base := init.third
  rw [← hd] at cap
  have e := header_effect s cap
  have mem : view (runDecoded header s) = reserve c.req (view s) := by
    unfold view
    rw [e.2.2.2.2.2.1,hd]
    rfl
  refine ⟨⟨e.2.2.2.2.2.2.1.trans h.regs.stack,
    e.2.2.2.2.2.2.2.2.1.trans h.regs.settings,
    e.2.2.2.2.2.2.2.2.2.1.trans h.regs.poly,
    e.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.z,
    e.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.work,
    e.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.proof,
    e.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.y⟩,
    ?_,e.2.2.2.2.2.2.2.1.trans h.live,mem,?_⟩
  · rw [e.2.2.2.2.1,p,BitVec.add_assoc];rfl
  · rw [mem]
    have l := h.active.ready.layout
    exact (reserve_frame l.valid _).keep l fun p hp => .inl (l.valid.space_inside p hp)

theorem Running.domainArgs_stage (h : Running c s) (p : s.pc = c.base + 80#64) :
    Staged c .domain s (runDecoded domainArgs s) (view s) := by
  have e := domainArgs_effect s
  have mem : view (runDecoded domainArgs s) = view s := by
    unfold view
    rw [e.2.2.1]
  refine ⟨⟨e.2.2.2.1.trans h.regs.stack,
    e.2.2.2.2.2.1.trans h.regs.settings,
    e.2.2.2.2.2.2.1.trans h.regs.poly,
    e.2.2.2.2.2.2.2.1.trans h.regs.z,
    e.2.2.2.2.2.2.2.2.1.trans h.regs.work,
    e.2.2.2.2.2.2.2.2.2.1.trans h.regs.proof,
    e.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.y⟩,
    ?_,e.2.2.2.2.1.trans h.live,mem,?_⟩
  · rw [e.2.1,p,BitVec.add_assoc];rfl
  · rw [mem]
    have l := h.active.ready.layout
    exact Preserved.same rfl

theorem Running.hitArgs_stage (h : Running c s) (p : s.pc = c.base + 220#64) :
    Staged c .hit s (runDecoded hitArgs s) (reserve c.req (view s)) := by
  have cap := h.grant_length
  change s.mem.canWrite ((c.entry.readReg64 .x3) + 655360#64) 8 = true at cap
  have wk : s.readReg64 .x22 = c.entry.readReg64 .x3 := h.regs.work
  rw [← wk] at cap
  have e := hitArgs_effect s cap
  have mem : view (runDecoded hitArgs s) = reserve c.req (view s) := by
    unfold view
    rw [e.2.2.2.2.2.2.1,wk]
    rfl
  refine ⟨⟨e.2.2.2.2.2.2.2.1.trans h.regs.stack,
    e.2.2.2.2.2.2.2.2.2.1.trans h.regs.settings,
    e.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.poly,
    e.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.z,
    e.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.work,
    e.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.proof,
    e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.y⟩,
    ?_,e.2.2.2.2.2.2.2.2.1.trans h.live,mem,?_⟩
  · rw [e.2.2.2.2.2.1,p,BitVec.add_assoc];rfl
  · rw [mem]
    have l := h.active.ready.layout
    exact (reserve_frame l.valid _).keep l fun p hp => .inl (l.valid.space_inside p hp)

theorem Running.linearArgs_stage (h : Running c s) (p : s.pc = c.base + 292#64) :
    Staged c .linear s (runDecoded linearArgs s) (mark c.req (view s)) := by
  have cap := h.grant_length
  change s.mem.canWrite ((c.entry.readReg64 .x3) + 655360#64) 8 = true at cap
  have wk : s.readReg64 .x22 = c.entry.readReg64 .x3 := h.regs.work
  rw [← wk] at cap
  have more := h.grant_arena
  change s.mem.canWrite (c.entry.readReg64 .x3 + 655368#64) 8 = true at more
  rw [← wk] at more
  have e := linearArgs_effect s cap more
  have mem : view (runDecoded linearArgs s) = mark c.req (view s) := by
    unfold view
    rw [e.2.2.2.2.2.2.1,wk]
    rfl
  refine ⟨⟨e.2.2.2.2.2.2.2.1.trans h.regs.stack,
    e.2.2.2.2.2.2.2.2.2.1.trans h.regs.settings,
    e.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.poly,
    e.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.z,
    e.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.work,
    e.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.proof,
    e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.regs.y⟩,
    ?_,e.2.2.2.2.2.2.2.2.1.trans h.live,mem,?_⟩
  · rw [e.2.2.2.2.2.1,p,BitVec.add_assoc];rfl
  · rw [mem]
    have l := h.active.ready.layout
    exact (mark_frame l.valid _).keep l fun p a => .inl
      (a.elim (l.valid.length_inside p) (l.valid.arena_inside p))


end Crypto.Kzg.ProofImpl.ARM64
