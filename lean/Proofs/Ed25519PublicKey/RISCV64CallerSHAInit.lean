import Proofs.Ed25519PublicKey.RISCV64CallerExpandSeed
import Proofs.Ed25519PublicKey.RISCV64BorrowedPublicKey
import Proofs.SHA512Block.RISCV64SeedWrapperInitAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey (CallerGeometry stackAllocation literalRegion)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SeedWrapperInitMemory SeedWrapperInitialization seedWrapperInitialization_fromMemory
  wrapperFrame wrapperIV)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell caller_region_contains_offset)

structure CallerSHAInitialization (s : CPU) : Prop where
  expand : CallerExpandMemory s
  wrapper : CallerText Crypto.SHA512SeedImage.RISCV64.entry (s.pc - 2944#64) 88 s
  init : CallerText Crypto.SHA512SeedImage.RISCV64.init (s.pc - 2848#64) 82 s
  ivRAM : RAMWindow (s.pc - 64#64) 64
  ivRead : ∀ j < 64, s.mem.canRead (s.pc - 64#64 + BitVec.ofNat 64 j) 1 = true
  ivBytes : ∀ j : Fin 64, s.mem.read8 (s.pc - 64#64 + BitVec.ofNat 64 j.val) =
      Crypto.SHA512.RISCV64IV[j.val]!.toBitVec
  pcAligned : s.pc.toNat % 8 = 0

theorem hashEntry_eq (s : CPU) : expandSeedHashEntry (publicKeyExpandEntry s) =
    execute (publicKeySaveCode ++ publicKeyExpandCall ++ expandPrefixCode) s := by
  rw [execute_append, ← expandEntry_exec, expandPrefix_result]
  rfl

theorem shaFrame (s : CPU) (seed : Vector UInt8 32)
    (view : ExpandHashEntryView (expandSave (publicKeyExpandEntry s)) (expandSeedHashEntry (publicKeyExpandEntry s)) seed) :
    wrapperFrame (expandSeedHashEntry (publicKeyExpandEntry s)) = regionSlice (stackAllocation .rvLinux (s.reg 2#5)) 864 320 := by
  have saved : (expandSave (publicKeyExpandEntry s)).reg 2#5 = reservedStack (publicKeyExpandEntry s) 64 := by
    unfold expandSave CPU.reg
    rw [(caller_enter_execution (publicKeyExpandEntry s) 64).1]
    change ((publicKeyExpandEntry s).put 2#5 (reservedStack (publicKeyExpandEntry s) 64)).reg 2#5 = _
    simp
  have sp : (expandSeedHashEntry (publicKeyExpandEntry s)).reg 2#5 = (s.reg 2#5 - 1664#64) + 1184#64 :=
    view.stack.trans (saved.trans (expandEntry_frame s))
  have shape : (wrapperFrame (expandSeedHashEntry (publicKeyExpandEntry s))).base =
      (s.reg 2#5 - 1664#64) + 864#64 := by
    unfold wrapperFrame
    change reservedStack (expandSeedHashEntry (publicKeyExpandEntry s)) 208 = _
    rw [reservedStack, sp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact congrArg (fun p : Addr => Crypto.Baseline.Region.mk p 320) shape

theorem wrapperPc (s : CPU) (seed : Vector UInt8 32)
    (view : ExpandHashEntryView (expandSave (publicKeyExpandEntry s)) (expandSeedHashEntry (publicKeyExpandEntry s)) seed) :
    (expandSeedHashEntry (publicKeyExpandEntry s)).pc = s.pc - 2944#64 := by
  have entered : (publicKeyExpandEntry s).pc = s.pc + 880#64 := by
    rw [(top_expand s).1,
      show (publicKeySaved s).pc = _ from (caller_enter_execution s 192).2.1, BitVec.add_assoc]
    rfl
  have saved : (expandSave (publicKeyExpandEntry s)).pc = (publicKeyExpandEntry s).pc + 28#64 :=
    (caller_enter_execution (publicKeyExpandEntry s) 64).2.1
  rw [view.target, saved, entered, BitVec.sub_eq_add_neg]
  simp only [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

attribute [local irreducible] publicKeyExpandEntry in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem publicKeySHAInit_memory (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    SeedWrapperInitMemory (expandSeedHashEntry (publicKeyExpandEntry s)) := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let setup := publicKeyExpandPrefix_fromCaller s call.expand
  have input := publicKeyExpand_seedInput s seed geometry bytes
  have view : ExpandHashEntryView (expandSave expand) sha seed := expandHashEntry_effect _ seed input
  have pc : sha.pc = s.pc - 2944#64 := wrapperPc s seed view
  have initPC : sha.pc + 96#64 = s.pc - 2848#64 := by
    rw [pc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have wrText := expandPrefix_keepsText expand setup (callerText_atExpandEntry call.expand.entry call.wrapper)
  have initText := expandPrefix_keepsText expand setup (callerText_atExpandEntry call.expand.entry call.init)
  have frame : wrapperFrame sha = regionSlice (stackAllocation .rvLinux (s.reg 2#5)) 864 320 :=
    shaFrame s seed view
  have roll : (wrapperFrame sha).base = (s.reg 2#5 - 1664#64) + 864#64 :=
    congrArg Crypto.Baseline.Region.base frame
  have iv : wrapperIV sha = literalRegion .rvLinux s.pc .initialHash := by
    unfold wrapperIV literalRegion Crypto.Ed25519.PublicKey.regionAt Crypto.Ed25519.PublicKey.literalExtent
    rw [pc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have ivBase : (wrapperIV sha).base = s.pc - 64#64 := by
    rw [iv]
    change s.pc + (-64#64) = s.pc - 64#64
    exact (BitVec.sub_eq_add_neg _ _).symm
  have sp : sha.reg 2#5 = s.reg 2#5 - 480#64 := by
    have saved : (expandSave expand).reg 2#5 = reservedStack expand 64 := by
      unfold expandSave CPU.reg
      rw [(caller_enter_execution expand 64).1]
      change (expand.put 2#5 (reservedStack expand 64)).reg 2#5 = reservedStack expand 64
      simp
    rw [view.stack, saved, reservedStack, show expand.reg 2#5 = _ from publicKeyExpand_entryStack s,
      reservedStack, BitVec.sub_sub]
    rfl
  have eval : sha = execute (publicKeySaveCode ++ publicKeyExpandCall ++ expandPrefixCode) s := hashEntry_eq s
  refine ⟨pc.symm ▸ wrText, initPC.symm ▸ initText, ?_, ?_, frame.symm ▸ regionSlice_valid _ _ _ geometry.stackValid (by change 864 + 320 ≤ 1664; decide), ?_,
    ?_, iv.symm ▸ geometry.literalExtent .initialHash, ivBase.symm ▸ call.ivRAM, ?_, ?_, ?_⟩
  · rw [pc, BitVec.toNat_sub]
    change (2^64 - 2944 + s.pc.toNat) % 2^64 % 8 = 0
    have h := call.pcAligned
    omega
  · rw [sp, BitVec.toNat_sub]
    change (2^64 - 480 + (s.reg 2#5).toNat) % 2^64 % 16 = 0
    have h := call.expand.entry.stackAligned
    omega
  · rw [roll]
    exact call.expand.entry.stackRAM.offset (k := 864) (size := 320) (by decide) (by decide)
  · have permission := (execute_grants (publicKeySaveCode ++ publicKeyExpandCall ++ expandPrefixCode) s
      ((wrapperFrame sha).base) 320).1
    rw [show sha.mem = _ from congrArg CPU.mem eval, permission, roll]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j small
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp call.expand.entry.stackWrite _ (by omega)
  · intro j fit
    have res := (execute_grants (publicKeySaveCode ++ publicKeyExpandCall ++ expandPrefixCode) s
      ((wrapperIV sha).base + BitVec.ofNat 64 j) 1).2
    rw [show sha.mem = _ from congrArg CPU.mem eval]
    exact res (by rw [ivBase]; exact call.ivRead j fit)
  · intro j
    let p := (wrapperIV sha).base + BitVec.ofNat 64 j.val
    have member : (literalRegion .rvLinux s.pc .initialHash).Contains p := by
      change (literalRegion .rvLinux s.pc .initialHash).Contains ((wrapperIV sha).base + BitVec.ofNat 64 j.val)
      rw [iv]
      exact caller_region_contains_offset _ (geometry.literalExtent .initialHash) _ j.isLt
    have held : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
      cases writable : ((s.mem.perm p).w && !(s.mem.perm p).x)
      · rfl
      · exact (geometry.separates p (.inr (.inl ⟨.initialHash, member⟩)) (rights.write p writable)).elim
    obtain ⟨_, rootPath⟩ := rootStub_replay s call.expand.entry
    have original : expand.mem.cells p = s.mem.cells p := replay_keepsUnwritable rootPath p held
    have preserved : ((expand.mem.perm p).w && !(expand.mem.perm p).x) = false := by
      rw [show expand.mem.perm p = s.mem.perm p from
        (congrArg (fun state : CPU => state.mem.perm p) (expandEntry_exec s)).trans (execute_perm _ s p)]
      exact held
    have after := expandPrefix_keepsUnwritable expand setup p preserved
    exact (read8_of_cell p (after.trans original)).trans (by change s.mem.read8 ((wrapperIV sha).base + _) = _; rw [ivBase]; exact call.ivBytes j)
  · intro p touch
    rw [frame, iv] at touch
    exact geometry.literalStack .initialHash p ⟨touch.2, regionSlice_inside _ _ _ geometry.stackValid (by change 864 + 320 ≤ 1664; decide) p touch.1⟩

end Crypto.Ed25519.PublicKey.RISCV64
