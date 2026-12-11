import Proofs.Ed25519PointAdd.RISCV64Dispatch
import Proofs.Ed25519PublicKey.RISCV64PointSnapshot

namespace Crypto.Ed25519.PointAdd.RISCV64

set_option maxRecDepth 12000

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (SnapshotDisjoint snapshotBase snapshotCode snapshotWord
  snapshot_effect snapshot_words)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_inside disjointSlices)

def captureSource (right : Bool) : Reg := if right then 11#5 else 10#5
def captureOffset (right : Bool) : Nat := if right then 128 else 0
def sourceArea (s : CPU) (right : Bool) := if right then rightRegion s else inputRegion s
def spill (s : CPU) (right : Bool) := slice (stackRegion s) (64 + captureOffset right) 128
def middle (s : CPU) := execute (snapshotCode 10#5 0 16) (saved s)
def captureBefore (s : CPU) (right : Bool) := if right then middle s else saved s
def captureAfter (s : CPU) (right : Bool) := if right then capturedCPU s else middle s

theorem captureEquation (s : CPU) (right : Bool) : captureAfter s right =
    execute (snapshotCode (captureSource right) (captureOffset right) 16) (captureBefore s right) := by
  cases right
  · rfl
  · exact execute_append _ _ _

theorem spillShape (s : CPU) (right : Bool) :
    (spill s right).base = reservedStack s 576 + BitVec.ofNat 64 (captureOffset right) := by
  cases right <;>
    change s.reg 2#5 - 752#64 + _ = s.reg 2#5 - 688#64 + _ <;> bv_omega

theorem spillValid {base : Addr} (c : Invocation base) (right : Bool) :
    (spill c.cpu right).Valid := by
  cases right
  · exact (c.stack.ram.offset (k := 64) (size := 128) (by decide) (by decide)).noWrap
  · exact (c.stack.ram.offset (k := 192) (size := 128) (by decide) (by decide)).noWrap

theorem spillInside {base : Addr} (c : Invocation base) (right : Bool) (p : Addr)
    (seen : (spill c.cpu right).Contains p) : (stackRegion c.cpu).Contains p := by
  cases right
  · exact slice_inside c.stack.ram.noWrap (by decide : 64 + 128 ≤ 752) (by decide) p seen
  · exact slice_inside c.stack.ram.noWrap (by decide : 192 + 128 ≤ 752) (by decide) p seen

private theorem sourceValid {base : Addr} (c : Invocation base) (right : Bool) :
    (sourceArea c.cpu right).Valid := by
  cases right
  · exact c.inputRAM.noWrap
  · exact c.rightRAM.noWrap

private theorem sourceShared {base : Addr} (c : Invocation base) (right : Bool) {p : Addr}
    (seen : (sourceArea c.cpu right).Contains p) : shared base c.cpu p := by
  cases right
  · exact .inr (.inr (.inl seen))
  · exact .inr (.inr (.inr (.inl seen)))

private theorem wordInside (r : Region) (valid : r.Valid) (size : r.bytes = 128)
    (i : Fin 16) (j : Fin 8) :
    r.Contains (r.base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ valid
  rw [size]
  have := i.isLt
  have := j.isLt
  omega

private theorem captureDisjoint {base : Addr} (c : Invocation base) (right : Bool)
    (ptr : (captureBefore c.cpu right).reg (captureSource right) = (sourceArea c.cpu right).base)
    (sp : (captureBefore c.cpu right).reg 2#5 = reservedStack c.cpu 576) :
    SnapshotDisjoint (captureBefore c.cpu right) (captureSource right) (captureOffset right) := by
  intro i j
  rw [ptr, snapshotBase, sp, ← spillShape]
  have shape : (sourceArea c.cpu right).bytes = 128 := by cases right <;> rfl
  exact caller_outside_delta (spill c.cpu right) (spillValid c right) _ (fun p =>
    c.stackShared _ (spillInside c right _ p)
      (sourceShared c right (wordInside _ (sourceValid c right) shape i j)))

private theorem noTemporary (right : Bool) : captureSource right ≠ 5#5 := by cases right <;> decide

theorem captureContext {base : Addr} (c : Invocation base) (right : Bool) :
    (captureBefore c.cpu right).reg (captureSource right) = (sourceArea c.cpu right).base ∧
    (captureBefore c.cpu right).reg 2#5 = reservedStack c.cpu 576 := by
  have a := saved_regs c.cpu
  cases right
  · exact ⟨a.2.1, a.1⟩
  · have d := captureDisjoint c false a.2.1 a.1
    have e := snapshot_effect (saved c.cpu) 10#5 (by decide) 0 16 (by decide) d
    exact ⟨(e.preserved 11#5 (by decide)).trans a.2.2.1, (e.preserved 2#5 (by decide)).trans a.1⟩

theorem captureEffect {base : Addr} (c : Invocation base) (right : Bool) :
    Crypto.Ed25519.PublicKey.RISCV64.PointSnapshot (captureBefore c.cpu right)
      (captureAfter c.cpu right) (captureSource right) (captureOffset right) 16 := by
  rw [captureEquation]
  exact snapshot_effect _ _ (noTemporary right) _ _ (by decide)
    (captureDisjoint c right (captureContext c right).1 (captureContext c right).2)

theorem snapshot_regs {base : Addr} (c : Invocation base) :
    (capturedCPU c.cpu).reg 2#5 = reservedStack c.cpu 576 ∧
      (capturedCPU c.cpu).reg 8#5 = (outputRegion c.cpu).base ∧
      (capturedCPU c.cpu).pc = base + 250#64 := by
  have a := saved_regs c.cpu
  have keep (r : Reg) (fact : (copyCode.all fun op =>
      decide (op.target ≠ some r)) = true) :
      (execute copyCode (saved c.cpu)).reg r = (saved c.cpu).reg r :=
    Crypto.Ed25519.FePow.RISCV64.execute_keeps_register copyCode (saved c.cpu) r fact
  refine ⟨(keep 2#5 (by decide +kernel)).trans a.1,
    (keep 8#5 (by decide +kernel)).trans a.2.2.2.1, ?_⟩
  unfold capturedCPU
  rw [Crypto.SHA512Block.RISCV64.run_linear_pc _ _ (by decide +kernel), a.2.2.2.2, c.entry, BitVec.add_assoc]
  rfl

theorem outsideSpill {base : Addr} (c : Invocation base) (right : Bool) (p : Addr)
    (away : ¬(spill c.cpu right).Contains p) :
    (captureAfter c.cpu right).mem.cells p = (captureBefore c.cpu right).mem.cells p := by
  rw [(captureEffect c right).memory, snapshotBase, (captureContext c right).2, ← spillShape]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (spillValid c right) _ away)

private theorem savedOriginal {base : Addr} (c : Invocation base) (p : Addr) (held : shared base c.cpu p) :
    (saved c.cpu).mem.cells p = c.cpu.mem.cells p := by
  obtain ⟨_, path⟩ := saved_path c
  apply path.keepsUnwritable
  apply Bool.eq_false_iff.mpr
  intro h
  rcases c.permissions.write _ h with stk | out
  · exact c.stackShared _ stk held
  · exact c.outputShared _ out held

set_option maxHeartbeats 2400000 in
theorem snapshot_original {base : Addr} (c : Invocation base) (right : Bool) (i : Fin 16) :
    (capturedCPU c.cpu).mem.read64 ((spill c.cpu right).base + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.mem.read64 ((sourceArea c.cpu right).base + BitVec.ofNat 64 (8 * i.val)) := by
  have context := captureContext c right
  have snap := snapshot_words _ _ (noTemporary right) _ (captureDisjoint c right context.1 context.2) i
  rw [← captureEquation, snapshotBase, context.2, ← spillShape, snapshotWord, context.1] at snap
  cases right
  · refine (read64_eq_of_cells _ ?_).trans (snap.trans (read64_eq_of_cells _ ?_))
    · intro j
      apply outsideSpill c true
      intro hit
      have inside := wordInside (spill c.cpu false) (spillValid c false) rfl i j
      exact disjointSlices c.stack.ram.noWrap (by decide : 64+128 ≤ 752)
        (by decide : 192+128 ≤ 752) (by decide) (by decide) (by decide) _ ⟨inside, hit⟩
    · intro j
      exact savedOriginal c _ (sourceShared c false (wordInside _ c.inputRAM.noWrap rfl i j))
  · refine snap.trans (read64_eq_of_cells _ ?_)
    intro j
    have held := sourceShared c true (wordInside _ c.rightRAM.noWrap rfl i j)
    exact (outsideSpill c false _ (fun hit => c.stackShared _ (spillInside c false _ hit) held)).trans
      (savedOriginal c _ held)

end Crypto.Ed25519.PointAdd.RISCV64
