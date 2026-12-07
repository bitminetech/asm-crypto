import Proofs.SHA512Final.RISCV64Entry

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset allPerm_true_iff)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase forwardEven)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)

def context (s : CPU) : Region := ⟨s.reg 10#5, 200⟩
def saveRegion (s : CPU) : Region := ⟨reservedStack s 0, 112⟩
def marker (s : CPU) (input : Input) := s.reg 10#5 + 72#64 + (input.count &&& 127#64)

structure MarkerEntry (base : Addr) (s : CPU) (input : Input) : Prop
    extends Entry base s input where
  contextValid : (context s).Valid
  savesValid : (saveRegion s).Valid
  contextSaves : (context s).Disjoint (saveRegion s)
  contextAligned : (s.reg 10#5).toNat % 8 = 0
  countRead : s.mem.canRead (s.reg 10#5 + 64#64) 8 = true
  countRAM : RAMWindow (s.reg 10#5 + 64#64) 8
  markerWrite : s.mem.canWrite (marker s input) 1 = true
  markerRAM : RAMWindow (marker s input) 1

private theorem marker_accesses (s : CPU) (bytes : Addr)
    (count : s.mem.read64 (s.reg 10#5 + 64#64) = bytes) :
    dataEvents seedFinalPrefix s =
      [.read (s.reg 10#5 + 64#64) .double, .write (seedBuffer s + (bytes &&& 127#64)) .byte] := by
  have word : s.mem.read64 (s.regs[10] + 64#64) = bytes := by simpa [CPU.reg] using count
  simp (config := {decide := true}) [seedFinalPrefix, dataEvents, seedBuffer, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Width.load, Width.store, CPU.advance, CPU.put, CPU.reg, word,
    BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem marker_count {base s input} (entry : MarkerEntry base s input) :
    (seedFinalizeEntered s).mem.read64 ((seedFinalizeEntered s).reg 10#5 + 64#64) = input.count := by
  let after := seedFinalizeEntered s
  have memory := (caller_enter_execution s 0).2.2
  rw [(markGeometry s).2.1]
  refine Eq.trans ?_ entry.count
  apply read64_eq_of_cells
  intro j
  let p := s.reg 10#5 + 64#64 + BitVec.ofNat 64 j.val
  have contains : (context s).Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ entry.contextValid
    change 64 + j.val < 200
    have := j.isLt
    omega
  have distance := caller_outside_delta (saveRegion s) entry.savesValid p
    (fun overlap => entry.contextSaves p ⟨contains, overlap⟩)
  have gap : 104 ≤ (p - savedBase s).toNat := (by decide : 104 ≤ 112).trans distance
  exact (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans
    (writeWords_outside s.mem (savedBase s) (fun k => s.reg (frameSlot k).register) 13 p gap)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
noncomputable def markerAccess {base s input} (entry : MarkerEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    Part seedFinalPrefixImage seedFinalPrefix (seedFinalizeEntered s) := by
  let after := seedFinalizeEntered s
  obtain ⟨_, native⟩ := save_replays entry.toEntry scope permissions
  let text := (Classical.choice entry.text).native native
  have geometry := markGeometry s
  have readAt : after.reg 10#5 + 64#64 = s.reg 10#5 + 64#64 := congrArg (· + 64#64) geometry.2.1
  have writeAt : seedBuffer after + (input.count &&& 127#64) = marker s input := by
    unfold seedBuffer marker
    rw [geometry.2.1]
  have grant (event : Access) (used : event ∈ dataEvents seedFinalPrefix after) :
      event.permitted after.mem = true ∧ RAMWindow event.span.1 event.span.2 := by
    rw [marker_accesses after input.count (marker_count entry)] at used
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
    rcases used with rfl | rfl
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      rw [readAt]
      refine ⟨⟨aligned_add _ _ entry.contextAligned (by decide), native.keepsRead _ _ entry.countRead⟩, ?_⟩
      simpa only [Access.span, Width.bytes, readAt] using entry.countRAM
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨Nat.mod_one _, ?_⟩, ?_⟩
      · rw [writeAt]
        apply (allPerm_true_iff _ _ _ _).mpr
        intro k fits
        rw [native.permissions]
        exact (allPerm_true_iff _ _ _ _).mp entry.markerWrite k fits
      · simpa only [Access.span, Width.bytes, writeAt] using entry.markerRAM
  have split : final.take 14 ++ seedFinalPrefixImage ++ final.drop 24 = final := by decide +kernel
  have position : after.pc = base + 28#64 := geometry.1.trans (congrArg (· + 28#64) entry.pc)
  have even : after.pc.toNat % 2 = 0 := by
    rw [position]
    exact forwardEven base 28 entry.aligned (by decide)
  exact segmentFromLoadedText base (final.take 14) seedFinalPrefixImage (final.drop 24) seedFinalPrefix
    position even (by rw [split]; exact text.loaded) (byteLength final + 2) text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun e h => (grant e h).1) (fun e h => (grant e h).2)

set_option maxRecDepth 16384 in
theorem marker_replays {base s input} (entry : MarkerEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (execute seedFinalPrefix (seedFinalizeEntered s)) := by
  obtain ⟨a, before⟩ := save_replays entry.toEntry scope permissions
  have marker := finalPrefix_borrowed (scope := scope) _
    (markerAccess entry scope permissions)
  obtain ⟨b, after⟩ := BorrowedPhase.fromSeed marker (permissions.preserved before.permissions)
  exact ⟨a ++ b, before.append after⟩

end Crypto.SHA512Final.RISCV64
