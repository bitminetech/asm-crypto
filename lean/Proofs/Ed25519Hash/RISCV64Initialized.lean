import Proofs.SHA512Update.ARM64RefillReference
import Proofs.Ed25519Hash.RISCV64Descriptor
import Proofs.Ed25519Hash.RISCV64InitChild
import Proofs.Ed25519Hash.ReferenceBridge

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText observePolyCode forwardEven)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Poly1305.RISCV64 (execute aligned_add)
open Crypto.SHA512.RISCV64 (buffer pool rvRun)
open Crypto.SHA512Update.ARM64 (readInput read_chain_word)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell allPerm_true_iff)
open Crypto.Ed25519.Hash (initial input_eq_of_components)

def shaBase (base : Addr) := base + shaBaseOffset

def initBase (base : Addr) := shaBase base + 96#64

def ivBase (base : Addr) := shaBase base + 2968#64

def initEntry (s : CPU) (words : Nat) : CPU := execute (HashChild.phase .init).program (copied s words)

def initialized (s : CPU) (words : Nat) : CPU := rvRun (initEntry s words)

structure InitLink (base : Addr) (s : CPU) : Prop where
  aligned : base.toNat % 8 = 0
  code : CallerText Crypto.SHA512SeedImage.RISCV64.init (initBase base) 82 s
  ivRAM : RAMWindow (ivBase base) 64
  ivRead : ∀ j < 64, s.mem.canRead (ivBase base + BitVec.ofNat 64 j) 1 = true
  ivBytes : ∀ j : Fin 64, s.mem.read8 (ivBase base + BitVec.ofNat 64 j.val) =
    Crypto.SHA512.RISCV64IV[j.val]!.toBitVec
  ivImmutable : ∀ j < 64, ((s.mem.perm (ivBase base + BitVec.ofNat 64 j)).w &&
    !(s.mem.perm (ivBase base + BitVec.ofNat 64 j)).x) = false
  separate : (Region.mk (frameBase s) 72).Disjoint ⟨ivBase base, 64⟩

private theorem relative (base : Addr) : ivBase base = initBase base + 2872#64 := by
  simp only [ivBase, initBase, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem initMemory {base : Addr} {s z : CPU} {words : Nat} {P : Addr → Prop} {events}
    (m : OpeningMemory s words) (link : InitLink base s)
    (path : BorrowedSailTrace P s events z) (stack : z.reg 10#5 = frameBase s)
    (code : z.pc = initBase base) (returnWord : z.reg 1#5 = base + 70#64) :
    InitMemory z := by
  have iv : pool z = ivBase base := by rw [pool, code, relative]
  have state : buffer z = frameBase s := stack
  have text := link.code.native path
  have wrapperEven : base.toNat % 2 = 0 := by have := link.aligned; omega
  have stateRAM : RAMWindow (buffer z) 72 := state.symm ▸ m.frame.ram.prefix (by decide)
  have pcEven : z.pc.toNat % 2 = 0 := by
    rw [code, initBase, shaBase, BitVec.add_assoc]
    have alignedPC := aligned_add base (shaBaseOffset + 96#64) link.aligned (by decide +kernel)
    omega
  have stateAligned : (buffer z).toNat % 8 = 0 := by
    rw [state]
    have := frameAligned s m.frame.aligned
    omega
  have ivAligned : (pool z).toNat % 8 = 0 := by
    rw [iv, ivBase, shaBase, BitVec.add_assoc]
    exact aligned_add _ _ link.aligned (by decide +kernel)
  have slotWrite : z.mem.canWrite (buffer z) 72 = true := by
    rw [state]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    rw [path.permissions]
    exact (allPerm_true_iff _ _ _ _).mp m.frame.write i (by omega)
  refine ⟨⟨code.symm ▸ text, pcEven, stateAligned, ivAligned, stateRAM, iv.symm ▸ link.ivRAM,
    slotWrite, ?_⟩, stateRAM.noWrap, by unfold initIV; rw [iv]; exact link.ivRAM.noWrap, ?_, ?_, ?_⟩
  · intro j hj
    rw [iv]
    exact path.keepsRead _ _ (link.ivRead j hj)
  · simpa only [initWrites, initIV, state, iv] using link.separate
  · intro j
    rw [iv]
    exact (read8_of_cell _ (path.keepsUnwritable _ (link.ivImmutable j.val j.isLt))).trans (link.ivBytes j)
  · rw [returnWord]
    exact forwardEven base 70 wrapperEven (by decide)

structure InitView (s : CPU) (base : Addr) (words : Nat) : Prop where
  pc : (initialized s words).pc = base + 70#64
  sp : (initialized s words).reg 2#5 = frameBase s
  output : (initialized s words).reg 8#5 = s.reg 13#5
  message : (initialized s words).reg 9#5 = s.reg 12#5
  beforeInit : ∀ p, ¬(Region.mk (frameBase s) 72).Contains p →
    (initialized s words).mem.cells p = (copied s words).mem.cells p
  context : readInput (initialized s words).mem (frameBase s) = initial

def initializedEvents (s : CPU) (words : Nat) : List (List Access) :=
  (copiedEvents s words ++ observePolyCode (HashChild.phase .init).program (copied s words)) ++
    observePolyCode Crypto.SHA512.rvOps (initEntry s words)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
attribute [local irreducible] rvRun in
theorem initialized_replay {base : Addr} {s : CPU} {words : Nat} {scope : BorrowScope}
    (text : WrapperText base s) (entry : s.pc = base)
    (rights : ScopedPermissions scope s.mem) (opening : OpeningMemory s words)
    (linked : InitLink base s) :
    BorrowedSailTrace scope.protected s (initializedEvents s words) (initialized s words) ∧
      InitView s base words := by
  obtain ⟨before, openingView, place⟩ := copied_replay text entry rights opening
  have copyView := prefix_effect _ _ place words (Nat.le_refl _)
  have atCall : (copyPrefix (RISCV64.opened s) words).pc = base + BitVec.ofNat 64 (HashChild.phase .init).offset := by
    rw [copyView.pc, if_neg (Nat.lt_irrefl _), openingView.pc, BitVec.add_assoc]
    rfl
  obtain ⟨edge, stepped⟩ := linkedHandoff .init (text.keep before) atCall (rights.preserved before.permissions)
  have first := before.append stepped
  have stack := copyView.stack.trans openingView.stack
  have destination : (initEntry s words).reg 10#5 = frameBase s := edge.context.trans stack
  have g := initMemory opening linked first destination (by simpa [initBase, shaBase, HashChild.target, BitVec.add_assoc] using edge.pc)
    (by exact edge.link)
  obtain ⟨initializedPath, effect⟩ := init_replayed g (rights.preserved first.permissions)
  refine ⟨first.append initializedPath, ⟨effect.returns.trans edge.link, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (effect.kept 2#5 (by decide) (by decide)).trans
      ((edge.saved 2#5 (by decide) (by decide) (by decide)).trans stack)
  · exact (effect.kept 8#5 (by decide) (by decide)).trans
      ((edge.saved 8#5 (by decide) (by decide) (by decide)).trans (copyView.output.trans openingView.output))
  · exact (effect.kept 9#5 (by decide) (by decide)).trans
      ((edge.saved 9#5 (by decide) (by decide) (by decide)).trans (copyView.message.trans openingView.message))
  · intro p outside
    have notWritten : ¬(initWrites (initEntry s words)).Contains p := by
      change ¬(Region.mk ((initEntry s words).reg 10#5) 72).Contains p
      rw [destination]
      exact outside
    have delta := caller_outside_delta _ g.stateValid p notWritten
    have cells : (initialized s words).mem.cells p = (initEntry s words).mem.cells p :=
      effect.outside p delta
    have handoff : (initEntry s words).mem = (copied s words).mem := edge.memory
    change (initialized s words).mem.cells p = (copied s words).mem.cells p
    exact cells.trans (congrArg (fun mem : Arm64.Memory => mem.cells p) handoff)
  · apply input_eq_of_components
    · apply Crypto.Reference.SHA512Digest.stateWords_injective
      apply Vector.ext
      intro i hi
      change ((readInput (initialized s words).mem (frameBase s)).chain.words.get ⟨i, hi⟩) =
        Crypto.Reference.SHA512Block.initial.words.get ⟨i, hi⟩
      rw [read_chain_word]
      exact (congrArg (fun p => (initialized s words).mem.read64 (p + BitVec.ofNat 64 (8 * i))) destination.symm).trans
        (effect.words ⟨i, hi⟩)
    · change (initialized s words).mem.read64 (frameBase s + 64#64) = 0#64
      rw [← destination]
      exact effect.zero
    · have count : (readInput (initialized s words).mem (frameBase s)).count = 0#64 := by
        change (initialized s words).mem.read64 (frameBase s + 64#64) = 0#64
        rw [← destination]
        exact effect.zero
      have size : (readInput (initialized s words).mem (frameBase s)).tail.toArray.size = 0 := by
        rw [Vector.size_toArray, count]
        rfl
      apply Array.ext
      · exact size
      · intro i hi _
        rw [size] at hi
        omega

theorem InitView.descriptor {base : Addr} {s : CPU} {words : Nat} (init : InitView s base words)
    (m : OpeningMemory s words) (bytes : ByteArray) (width : bytes.size = 8 * words)
    (memory : EncodedByteList (copied s words).mem (descriptorAddress s) (prefixDescriptor bytes)) :
    EncodedByteList (initialized s words).mem (descriptorAddress s) (prefixDescriptor bytes) := by
  have valid : (Region.mk (frameBase s) 416).Valid := m.frame.ram.noWrap
  have layout : (prefixDescriptor bytes).WellFormed := by
    apply prefixDescriptor_layout bytes
    rcases m.length with rfl | rfl
    · exact .inl width
    · exact .inr width
  apply memory.preserved layout (extent := 88) (Nat.le_refl _) (regionSlice_valid _ 208 88 valid (by change 208 + 88 ≤ 416; decide))
  intro p inside
  apply init.beforeInit
  intro hit
  exact Crypto.HMACSHA256.regionSlices_disjoint (Region.mk (frameBase s) 416) 0 72 208 88 valid
    (by decide) (by change 208 + 88 ≤ 416; decide) p ⟨by simpa only [regionSlice, BitVec.add_zero] using hit, inside⟩

end Crypto.Ed25519.Hash.RISCV64
