import Proofs.BlsG2Mul.RISCVStandardGeometry

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.BlsG2Add.RISCV64 (ReadWindow WriteWindow)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)

variable {base : Addr} {s t : CPU} {events : Trace}

structure Current (c : Invocation base) (s : CPU) : Prop where
  placed : Placed c.cpu s
  grants : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true
  outside : ∀ p, ¬(scopeAt c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

theorem current (c : Invocation base) : Current c c.cpu :=
  ⟨c.placed,fun _ h => h,fun _ _ => rfl⟩

variable {c : Invocation base}

theorem Current.advance (h : Current c s) (run : Replay (linkedAt c.cpu) s events t)
    (frame : ∀ p, ¬(scopeAt c.cpu).exclusive p → t.mem.cells p = s.mem.cells p) : Current c t := by
  refine ⟨⟨run.keeps_code h.placed.loaded,?_,h.placed.even⟩,
    fun a ha => run.keeps_access a (h.grants a ha),fun p hp => (frame p hp).trans (h.outside p hp)⟩
  intro r
  simp only [Arm64.Memory.canExec,allPerm_eq_of_perm run.keeps_permissions (·.x)]
  exact h.placed.exec r

theorem Current.pool (ctx : Current c s) : BlsG2Add.RISCV64.Pool (addAnchor c.cpu) s := by
  have saved := ctx.outside
  have cells (p : Addr) (here : (poolRegion c.cpu).Contains p) : s.mem.cells p = c.cpu.mem.cells p := by
    apply saved
    intro written
    rcases written with dst | stack
    · exact c.outPool p ⟨dst,here⟩
    · exact c.stackPool p ⟨stack,here⟩
  constructor
  · change readWords s.mem (poolRegion c.cpu).base = _
    rw [← c.modulusMatches]
    have valid : (fieldRegion (poolRegion c.cpu).base).Valid := by
      have h := c.poolValid
      change (poolRegion c.cpu).base.toNat+56 ≤ 2^64 at h
      change (poolRegion c.cpu).base.toNat+48 ≤ 2^64
      omega
    apply read_field_agree _ valid
    intro p inside
    apply cells
    change (poolRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion c.cpu).base.toNat+48 at inside
    exact ⟨inside.1,by change p.toNat < (poolRegion c.cpu).base.toNat+56; omega⟩
  · intro op
    change readWords s.mem (arithmeticPool c.cpu op).base = _
    rw [← c.arithmeticModulus op]
    have width : 48 ≤ (arithmeticPool c.cpu op).bytes := by
      cases op
      · change 48 ≤ 48; decide
      · change 48 ≤ 48; decide
      · change 48 ≤ 56; decide
    have valid := c.arithmeticValid op
    apply read_field_agree _ (by
      change (arithmeticPool c.cpu op).base.toNat + 48 ≤ 2^64
      exact Nat.le_trans (Nat.add_le_add_left width _) valid)
    intro p inside
    apply saved
    have h : (arithmeticPool c.cpu op).Contains p := ⟨inside.1, by
      have hit : p.toNat < (arithmeticPool c.cpu op).base.toNat + 48 := inside.2
      change p.toNat < (arithmeticPool c.cpu op).base.toNat + (arithmeticPool c.cpu op).bytes
      omega⟩
    exact fun exclusive => exclusive.elim (fun out => c.outArithmetic op p ⟨out, h⟩)
      (fun stack => c.stackArithmetic op p ⟨stack, h⟩)
  · change s.mem.read64 ((poolRegion c.cpu).base + 48#64) = _
    rw [← c.inverseMatches]
    apply read64_eq_of_cells
    intro (i : Fin 8)
    apply cells
    rw [show 48#64 = BitVec.ofNat 64 48 by rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolValid _ (by change (48 : Nat) + i.val < 56; have := i.isLt; omega)


theorem Current.one (ctx : Current c s) :
    (readWords s.mem (oneRegion c.cpu).base).value = 2^384 % BlsFpNeg.modulus := by
  rw [← c.oneMatches]
  apply congrArg BlsFpNeg.Words.value
  apply read_field_agree _ (show (fieldRegion (oneRegion c.cpu).base).Valid from c.oneValid)
  intro p hit
  exact ctx.outside p (fun h => h.elim (fun out => c.outOne _ ⟨out,hit⟩) (fun st => c.stackOne _ ⟨st,hit⟩))

theorem Current.literal (ctx : Current c s) : InfinityModelLoaded s.mem (infinityRegion c.cpu).base := by
  intro i
  refine (read8_of_cell _ (ctx.outside _ ?_)).trans (c.literal i)
  have hit := caller_region_contains_offset _ c.infinityValid _ i.isLt
  exact fun h => h.elim (fun out => c.outInfinity _ ⟨out,hit⟩) (fun st => c.stackInfinity _ ⟨st,hit⟩)

theorem Current.padding (ctx : Current c s) : Padding c.cpu s := by
  have keep (r : FullImage) (i : Nat) (hi : i < 2) :
      s.mem.read8 ((extent c.cpu r).base + BitVec.ofNat 64 (byteLength ((linkedAt c.cpu).bytes r) + i)) =
      c.cpu.mem.read8 ((extent c.cpu r).base + BitVec.ofNat 64 (byteLength ((linkedAt c.cpu).bytes r) + i)) := by
    apply read8_of_cell
    apply ctx.outside
    have hit := caller_region_contains_offset _ (c.codeValid r) _ (Nat.add_lt_add_left hi (byteLength ((linkedAt c.cpu).bytes r)))
    exact fun h => h.elim (fun out => c.outCode r _ ⟨out,hit⟩) (fun st => c.stackCode r _ ⟨st,hit⟩)
  refine ⟨fun i hi => (keep .main i hi).trans (c.padding.main i hi),
    fun i hi => (keep (.add .wrapper) i hi).trans (c.padding.addition i hi),?_⟩
  intro i hi
  have eq := keep (.add (.child .wrapper)) i hi
  change s.mem.read8 ((doubleAnchor c.cpu).pc + _) = c.cpu.mem.read8 ((doubleAnchor c.cpu).pc + _) at eq
  rw [double_location] at eq
  exact eq.trans (c.padding.doubling i hi)

theorem Invocation.slot_read (d : Invocation base) (i : Slot) : ReadWindow (i.region d.cpu) d.cpu.mem := by
  cases i
  · rw [acc_slice]
    exact read_slice d.readStack _ _ (by decide) (by change _ ≤ 2752; decide)
  · rw [selected_slice]
    exact read_slice d.readStack _ _ (by decide) (by change _ ≤ 2752; decide)
  · exact d.readOutput

theorem Invocation.slot_write (d : Invocation base) (i : Slot) : WriteWindow (i.region d.cpu) d.cpu.mem := by
  cases i
  · rw [acc_slice]
    exact write_slice d.writeStack _ _ (by decide) (by change _ ≤ 2752; decide)
  · rw [selected_slice]
    exact write_slice d.writeStack _ _ (by decide) (by change _ ≤ 2752; decide)
  · exact d.writeOutput

#print axioms Current.advance
#print axioms Current.padding
end Crypto.BlsG2Mul.Standard.RISCV64
