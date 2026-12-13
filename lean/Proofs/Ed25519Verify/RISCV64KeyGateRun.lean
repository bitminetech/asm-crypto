import Proofs.Ed25519Verify.RISCV64RootDecodePair

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment observed)
open Crypto.Poly1305.RISCV64 (execute dataEvents PublicFlow publicPath savedBase)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Ed25519.Hash.RISCV64 (PlatformRegister)
open Crypto.SHA512Block.RISCV64 (wideLeave wideFrameOp)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restricted_scope restricted_read)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_register)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

def keyEvents (s : CPU) := observePolyCode (keyGateCode (s.reg 10#5 == 0#64)) s

private theorem keyKept (s : CPU) (r : Reg)
    (saved : r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 19#5) :
    (keyGate s).reg r = s.reg r := by
  unfold keyGate
  apply Crypto.Poly1305.RISCV64.execute_keeps_register
  rcases saved with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases (s.reg 10#5 == 0#64) <;> decide +kernel

theorem keyEvents_eq {s t : CPU} (pc : s.pc = t.pc) (status : s.reg 10#5 = t.reg 10#5) :
    keyEvents s = keyEvents t := by
  unfold keyEvents
  rw [← status]
  cases takes : (s.reg 10#5 == 0#64)
  · change [[Access.fetch s.pc 2], [.fetch (keyBranch.step s).pc 2],
        [.fetch ((keyBranch.step s).pc + 2#64) 2]] =
        [[Access.fetch t.pc 2], [.fetch (keyBranch.step t).pc 2],
        [.fetch ((keyBranch.step t).pc + 2#64) 2]]
    have edge : (keyBranch.step s).pc = (keyBranch.step t).pc := by
      rw [(keyBranch_effect s).1, (keyBranch_effect t).1, pc, status]
    rw [pc, edge]
  · change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
    rw [pc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem key_gate_run {scope : BorrowScope} {base : Addr} {root s : CPU}
    (text : CallerText image base extent s)
    (held : ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i))
    (pc : s.pc = base + 72#64) (even : base.toNat % 2 = 0) (loc : Locals root s)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ next out, Progress scope env tick m s (keyEvents s) next out ∧ Locals root out ∧ KeepsPlatform s out ∧
      out.pc = base + (if s.reg 10#5 = 0#64 then 78#64 else 422#64) ∧
      out.reg 10#5 = (if s.reg 10#5 = 0#64 then 0#64 else 5#64) ∧
      (∀ p, scope.protected p → out.mem.read8 p = s.mem.read8 p) := by
  have run := keyGate_replay (clipText text held) pc (by change s.pc.toNat % 2 = 0; rw [pc]; exact even_add even 72 (by decide))
    (restricted_scope scope s.mem)
  have bounded : (view scope s).reg 10#5 = s.reg 10#5 := view_register scope s _
  unfold keyGate at run
  rw [bounded] at run
  obtain ⟨next, out, just, after, sys, own, afterPC, regs, bytes⟩ :=
    replayResolved run env tick m board state
  have r (i : Reg) : out.reg i = (keyGate s).reg i := by simp only [CPU.reg, regs, keyGate]
  have keep (i : Reg) (h : i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 8#5 ∨ i = 9#5 ∨ i = 18#5 ∨ i = 19#5) :
      out.reg i = s.reg i := (r i).trans (keyKept s i h)
  have g := keyGate_effect s
  refine ⟨next, out, ⟨just, after, sys, own⟩,
    ⟨(keep 2 (by decide)).trans loc.1, (keep 8 (by decide)).trans loc.2.1,
      (keep 9 (by decide)).trans loc.2.2.1, (keep 18 (by decide)).trans loc.2.2.2.1,
      (keep 19 (by decide)).trans loc.2.2.2.2⟩, ?_, ?_, (r _).trans g.2.2.2, ?_⟩
  · intro i h
    rcases h with rfl | rfl <;> exact keep _ (by decide)
  · change out.pc = (keyGate s).pc at afterPC
    rw [afterPC, g.1, pc]
    split <;> bv_omega
  · intro p h
    exact (bytes p h).trans (congrArg (fun mem : Arm64.Memory => mem.read8 p) g.2.1)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem exitData (s : CPU) :
    dataEvents restore s =
      (List.range 13).map (fun i => Access.read (s.reg 2#5 + BitVec.ofNat 64 (608 + 8 * i)) .double) := by
  simp (config := {decide := true}) [restore, wideLeave, Crypto.Poly1305.RISCV64.callerLeave, wideFrameOp, frameSlots,
    dataEvents, Crypto.Poly1305.RISCV64.scalar, Crypto.SHA512Block.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, CPU.write, Crypto.RISCV64.Op.accesses]
  rfl

theorem exitGrants {scope : BorrowScope} {root s : CPU} (stack : RootStack root s) (loc : Locals root s)
    (holds : ∀ p, (rootFrame root).Contains p → scope.protected p) :
    ∀ a ∈ dataEvents restore (view scope s),
      a.permitted (view scope s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [exitData]
  intro a has
  obtain ⟨i, fit, rfl⟩ := List.mem_map.mp has
  have bound := List.mem_range.mp fit
  let off := 1888 + 8 * i
  have size : off + 8 ≤ 2000 := by dsimp [off]; omega
  have addr : (view scope s).reg 2#5 + BitVec.ofNat 64 (608 + 8 * i) =
      (rootFrame root).base + BitVec.ofNat 64 off := by
    rw [view_register, loc.1]
    unfold rootFrame Crypto.HMACSHA256.stackRegion off
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  rw [addr]
  have ram := stack.ram.offset size (by decide : 0 < 8)
  refine ⟨?_, ram⟩
  change ((((rootFrame root).base + BitVec.ofNat 64 off).toNat % 8 == 0) && (view scope s).mem.canRead _ 8) = true
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · apply beq_iff_eq.mpr
    exact (stack.slice off 8 size (by decide) (by dsimp [off]; omega)).aligned
  · rw [view_mem, restricted_read]
    · exact caller_region_read _ (rootFrame root) stack.ram.noWrap stack.readable off 8 size
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact holds _ (caller_region_contains_offset (rootFrame root) stack.ram.noWrap _ (by change off + j < 2000; omega))

end Crypto.Ed25519.Verify.RISCV64
