import Proofs.Ed25519Hash.RISCV64Frame

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution dataEvents aligned_add)
open Crypto.ARM64.Imported (allPerm_true_iff)

def prefixRegion (s : CPU) (words : Nat) : Region := ⟨s.reg 10#5, 8 * words⟩
def copiedRegion (s : CPU) (words : Nat) : Region := ⟨frameBase s + 232#64, 8 * words⟩

structure OpeningMemory (s : CPU) (words : Nat) : Prop where
  frame : FrameMemory s
  length : words = 4 ∨ words = 8
  count : s.mem.read64 (s.reg 11#5) = BitVec.ofNat 64 (8 * words)
  countAligned : (s.reg 11#5).toNat % 8 = 0
  countRead : s.mem.canRead (s.reg 11#5) 8 = true
  countRAM : RAMWindow (s.reg 11#5) 8
  countShared : ∀ j < 8, ((s.mem.perm (s.reg 11#5 + BitVec.ofNat 64 j)).w &&
    !(s.mem.perm (s.reg 11#5 + BitVec.ofNat 64 j)).x) = false
  prefixAligned : (s.reg 10#5).toNat % 8 = 0
  prefixRead : ∀ i < words, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 (8 * i)) 8 = true
  prefixRAM : RAMWindow (s.reg 10#5) (8 * words)
  separate : (copiedRegion s words).Disjoint (prefixRegion s words)

private theorem frameWriteAt {s : CPU} (m : FrameMemory s) (off : Nat) (inFrame : off + 8 ≤ 416) :
    s.mem.canWrite (frameBase s + BitVec.ofNat 64 off) 8 = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ _ _ _).mp m.write _ (by omega)

private theorem header_replay {base : Addr} {s : CPU} {words : Nat} {scope : BorrowScope}
    (text : WrapperText base s) (entry : s.pc = base)
    (rights : ScopedPermissions scope s.mem) (m : OpeningMemory s words)
    (front : BorrowedSailTrace scope.protected s (observePolyCode (callerEnter 304) s) (entered s)) :
    BorrowedSailTrace scope.protected (entered s) (observePolyCode wrapperHeader (entered s)) (opened s) := by
  have pc : (entered s).pc = base + 28#64 := by
    rw [entered, (caller_enter_execution s 304).2.1, entry]
  have shape : dataEvents wrapperHeader (entered s) =
      [.read (s.reg 11#5) .double,
       .write (frameBase s + 208#64) .double, .write (frameBase s + 216#64) .double,
       .write (frameBase s + 224#64) .double] := by
    rw [headerData, entered_stack, entered_reg s 11#5 (by decide)]
  have store (off : Nat) (fits : off + 8 ≤ 416) (aligned : off % 8 = 0) :
      (Access.write (frameBase s + BitVec.ofNat 64 off) .double).permitted (entered s).mem = true := by
    have sp : (frameBase s).toNat % 8 = 0 := by have := frameAligned s m.frame.aligned; omega
    have delta : (BitVec.ofNat 64 off).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (aligned_add _ _ sp delta),
      (allPerm_eq_of_perm front.permissions _ _ _).trans (frameWriteAt m.frame off fits)⟩
  apply wrapperPhase .header (text.keep front) pc (rights.preserved front.permissions)
  · intro a seen
    change a ∈ dataEvents wrapperHeader (entered s) at seen
    rw [shape] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr m.countAligned, front.keepsRead _ _ m.countRead⟩
    · exact store 208 (by decide) (by decide)
    · exact store 216 (by decide) (by decide)
    · exact store 224 (by decide) (by decide)
  · intro a seen
    change a ∈ dataEvents wrapperHeader (entered s) at seen
    rw [shape] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact m.countRAM
    · exact m.frame.ram.offset (k := 208) (size := 8) (by decide) (by decide)
    · exact m.frame.ram.offset (k := 216) (size := 8) (by decide) (by decide)
    · exact m.frame.ram.offset (k := 224) (size := 8) (by decide) (by decide)

structure OpenedView (s : CPU) (base : Addr) (words : Nat) : Prop where
  pc : (opened s).pc = base + 48#64
  stack : (opened s).reg 2#5 = frameBase s
  source : (opened s).reg 10#5 = s.reg 10#5
  destination : (opened s).reg 11#5 = frameBase s + 232#64
  length : (opened s).reg 12#5 = BitVec.ofNat 64 (8 * words)
  output : (opened s).reg 8#5 = s.reg 13#5
  message : (opened s).reg 9#5 = s.reg 12#5

theorem opened_view {base : Addr} {s : CPU} {words : Nat} {scope : BorrowScope}
    (entry : s.pc = base) (m : OpeningMemory s words)
    (front : BorrowedSailTrace scope.protected s (observePolyCode (callerEnter 304) s) (entered s)) :
    OpenedView s base words := by
  have h := header_effect (entered s)
  have count : (entered s).mem.read64 ((entered s).reg 11#5) = BitVec.ofNat 64 (8 * words) := by
    rw [entered_reg s 11#5 (by decide), ← m.count]
    exact read64_eq_of_cells _ (fun j => front.keepsUnwritable _ (m.countShared j.val j.isLt))
  refine ⟨?_, h.2.1.trans (entered_stack s), h.2.2.1.trans (entered_reg s _ (by decide)), ?_,
    h.2.2.2.1.trans count, h.2.2.2.2.2.1.trans (entered_reg s _ (by decide)),
    h.2.2.2.2.2.2.1.trans (entered_reg s _ (by decide))⟩
  · rw [opened, h.1, entered, (caller_enter_execution s 304).2.1, entry, BitVec.add_assoc]
    rfl
  · exact h.2.2.2.2.1.trans (congrArg (· + 232#64) (entered_stack s))

def openedEvents (s : CPU) : List (List Access) :=
  observePolyCode (callerEnter 304) s ++ observePolyCode wrapperHeader (entered s)

theorem opened_replay {base : Addr} {s : CPU} {words : Nat} {scope : BorrowScope}
    (text : WrapperText base s) (entry : s.pc = base)
    (rights : ScopedPermissions scope s.mem) (m : OpeningMemory s words) :
    BorrowedSailTrace scope.protected s (openedEvents s) (opened s) ∧ OpenedView s base words := by
  have first := frameEnter text entry rights m.frame
  exact ⟨first.append (header_replay text entry rights m first), opened_view entry m first⟩

private theorem room (m : OpeningMemory s words) : 232 + 8 * words ≤ 416 := by
  rcases m.length with rfl | rfl <;> decide

theorem OpenedView.placement {base : Addr} {s : CPU} {words : Nat}
    (shape : OpenedView s base words) (m : OpeningMemory s words) :
    PrefixPlacement (opened s) words := by
  refine ⟨m.length, shape.length, ?_, ?_, ?_⟩
  · change (prefixRegion (opened s) words).Valid
    simp only [prefixRegion, shape.source]
    exact m.prefixRAM.noWrap
  · change (Region.mk ((opened s).reg 11#5) (8 * words)).Valid
    rw [shape.destination]
    exact (m.frame.ram.offset (k := 232) (size := 8 * words) (room m)
      (by rcases m.length with rfl | rfl <;> decide)).noWrap
  · change (Region.mk ((opened s).reg 11#5) (8 * words)).Disjoint (prefixRegion (opened s) words)
    rw [shape.destination, show prefixRegion (opened s) words = prefixRegion s words from
      congrArg (fun p => Region.mk p (8 * words)) shape.source]
    exact m.separate

theorem OpenedView.copyGrants {base : Addr} {s : CPU} {words : Nat} {P : Addr → Prop}
    (shape : OpenedView s base words) (m : OpeningMemory s words)
    (front : BorrowedSailTrace P s (openedEvents s) (opened s)) : CopyGrants (opened s) words := by
  have sp : (frameBase s).toNat % 8 = 0 := by have := frameAligned s m.frame.aligned; omega
  have dest : (frameBase s + 232#64).toNat % 8 = 0 := aligned_add _ _ sp (by decide)
  have delta (i : Nat) : (BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
  have ptr (i : Nat) : frameBase s + 232#64 + BitVec.ofNat 64 (8 * i) =
      frameBase s + BitVec.ofNat 64 (232 + 8 * i) := by rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i fit
    change (Access.read ((opened s).reg 10#5 + BitVec.ofNat 64 (8 * i)) .double).permitted (opened s).mem = true
    rw [shape.source]
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (aligned_add _ _ m.prefixAligned (delta i)),
      front.keepsRead _ _ (m.prefixRead i fit)⟩
  · intro i fit
    change (Access.write ((opened s).reg 11#5 + BitVec.ofNat 64 (8 * i)) .double).permitted (opened s).mem = true
    rw [shape.destination]
    have allowed := frameWriteAt m.frame (232 + 8 * i) (by have := room m; omega)
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (aligned_add _ _ dest (delta i)),
      (allPerm_eq_of_perm front.permissions _ _ _).trans ((ptr i).symm ▸ allowed)⟩
  · intro i fit
    change RAMWindow ((opened s).reg 10#5 + BitVec.ofNat 64 (8 * i)) 8
    rw [shape.source]
    exact m.prefixRAM.offset (by omega) (by decide)
  · intro i fit
    change RAMWindow ((opened s).reg 11#5 + BitVec.ofNat 64 (8 * i)) 8
    rw [shape.destination, ptr]
    exact m.frame.ram.offset (by have := room m; omega) (by decide)

def copied (s : CPU) (words : Nat) : CPU := copyPrefix (opened s) words

def copiedEvents (s : CPU) (words : Nat) : List (List Access) :=
  openedEvents s ++ copyEvents (opened s) words

theorem copied_replay {base : Addr} {s : CPU} {words : Nat} {scope : BorrowScope}
    (text : WrapperText base s) (entry : s.pc = base)
    (rights : ScopedPermissions scope s.mem) (m : OpeningMemory s words) :
    BorrowedSailTrace scope.protected s (copiedEvents s words) (copied s words) ∧
      OpenedView s base words ∧ PrefixPlacement (opened s) words := by
  obtain ⟨opening, shape⟩ := opened_replay text entry rights m
  have place := shape.placement m
  have result := copyReplay (text.keep opening) shape.pc (rights.preserved opening.permissions)
    place (shape.copyGrants m opening) (Nat.le_refl words)
  exact ⟨opening.append result, shape, place⟩

end Crypto.Ed25519.Hash.RISCV64
