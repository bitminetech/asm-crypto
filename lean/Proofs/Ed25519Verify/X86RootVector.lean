import Proofs.Ed25519Verify.X86VectorBytes
import Proofs.Ed25519Verify.X86Cursor

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ObservedByte)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Native (VecOp vectorTrace vectorRun Replay)

def VectorBlock.area : VectorBlock → Nat × Nat
  | .prefix => (480, 64)
  | .zero => (576, 32)
  | .copyX => (256, 32)
  | .copyT => (352, 32)

theorem VectorBlock.areaBound (b : VectorBlock) : 1176 + b.area.1 + b.area.2 ≤ 1792 := by
  cases b <;> decide

private theorem trace_operation {ops pc regs} {e : Event} (member : e ∈ vectorTrace ops pc regs) :
    ∃ op ∈ ops, e.2.2 = op.relativeAccess regs := by
  induction ops generalizing pc with
  | nil => cases member
  | cons i tail ih =>
    rcases List.mem_cons.mp member with h | h
    · subst e
      exact ⟨i, List.mem_cons_self, rfl⟩
    · obtain ⟨op, occurs, access⟩ := ih h
      exact ⟨op, List.mem_cons_of_mem _ occurs, access⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem vector_touches {b : VectorBlock} {op : VecOp} {regs : Regs} {p : Val}
    (member : op ∈ b.code) (write : ObservedByte (op.relativeAccess regs) true p) :
    ∃ j < b.area.2, p = regs.get .rsp + BitVec.ofNat 64 (b.area.1 + j) := by
  cases b <;> simp only [VectorBlock.code, List.mem_cons, List.mem_singleton] at member
  all_goals repeat' (rcases member with member | member)
  all_goals try subst op
  all_goals simp only [VecOp.relativeAccess] at write
  all_goals obtain ⟨a, present, kind, j, fit, rfl⟩ := write
  all_goals simp only [List.mem_singleton, List.not_mem_nil] at present
  all_goals subst a
  all_goals try cases kind
  all_goals change j < 16 at fit
  all_goals simp only [VectorBlock.area]
  all_goals first
    | (refine ⟨j, by omega, ?_⟩; rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl)
    | (refine ⟨16+j, by omega, ?_⟩; rw [← Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]; rfl)
    | (refine ⟨32+j, by omega, ?_⟩; rw [← Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]; rfl)
    | (refine ⟨48+j, by omega, ?_⟩; rw [← Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]; rfl)

theorem EntryInput.vectorMembership {profile base scope root}
    (c : EntryInput profile base scope root) (b : VectorBlock) (j : Nat) (fit : j < b.area.2) :
    (regionSlice (frame root) (1176+b.area.1) b.area.2).Contains
      (root.regs.get .rsp - 664#64 + BitVec.ofNat 64 (b.area.1 + j)) := by
  have bound : 1176 + b.area.1 + b.area.2 ≤ 1840 := by have := b.areaBound; omega
  have fixed : (regionSlice (frame root) (1176+b.area.1) b.area.2).base =
      root.regs.get .rsp - 664#64 + BitVec.ofNat 64 b.area.1 := by
    have expose (n : Nat) (sp : Val) : sp - 1840#64 + BitVec.ofNat 64 (1176+n) =
        sp - 664#64 + BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      change sp - 1840#64 + 1176#64 + BitVec.ofNat 64 n = _
      bv_omega
    exact expose _ _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← fixed]
  exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.frameValid bound) j fit

theorem EntryInput.runVector {profile base scope root s seen} (c : EntryInput profile base scope root)
    (b : VectorBlock) (cursor : Cursor base root scope seen s b.offset) :
    Cursor base root scope (seen ++ vectorTrace b.code s.rip s.regs) (vectorRun b.code s) b.finish ∧
      (∀ p, ¬(regionSlice (frame root) (1176+b.area.1) b.area.2).Contains p →
        (vectorRun b.code s).mem.read p = s.mem.read p) := by
  obtain ⟨run, pc, regs, live⟩ := b.replay cursor.pc cursor.live (c.rootBytes cursor.replay)
    (c.vectors cursor.regs.stack cursor.regs.key cursor.regs.signature) c.ownsText c.keepsText
  have localFrame (p : Val) (outside : ¬(regionSlice (frame root) (1176+b.area.1) b.area.2).Contains p) :
      (vectorRun b.code s).mem.read p = s.mem.read p := by
    apply run.frameOutside
    intro e member write
    obtain ⟨op, occurs, access⟩ := trace_operation member
    rw [access] at write
    obtain ⟨j, fit, addr⟩ := vector_touches occurs write
    rw [cursor.regs.stack] at addr
    exact outside (addr.symm ▸ c.vectorMembership b j fit)
  exact ⟨cursor.advance run pc live (congrArg (fun r => r.get .rsp) regs)
      (fun i => congrArg (fun r : Regs => r.get (Crypto.X86_64.savedReg i)) regs)
      (fun j fit => localFrame _ (c.savedOutside b.areaBound j fit)), localFrame⟩

end Crypto.Ed25519.Verify.X86_64
