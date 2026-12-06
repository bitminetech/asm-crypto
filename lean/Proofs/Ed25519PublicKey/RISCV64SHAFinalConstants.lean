import Proofs.Ed25519PublicKey.RISCV64SHAFinalEntryFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey (CallerGeometry literalRegion)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final

attribute [local irreducible] seedFinalizeEntered seedWrapperFinalEntry seedWrapperUpdateReturn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem publicKeySHA_finalEntered_keepsUnwritable (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (updateText : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalText : CallerText finalImage (s.pc - 2560#64) 310 s)
    (p : Addr) (held : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (seedFinalizeEntered (seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s)))).mem.cells p = s.mem.cells p := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let opened := seedFinalizeEntered (seedWrapperFinalEntry sha)
  have memory := publicKeySHAInit_memory s seed call geometry rights bytes
  have init := seedWrapperInitialization_fromMemory sha memory
  have update := publicKeySHA_updatePlacement s seed call geometry rights bytes updateText stackRead
  have dispatch := publicKeySHA_finalDispatch s seed call geometry rights bytes updateText stackRead finalText
  have callUpdate := seedWrapperUpdateArgs_fromText sha init memory.wrapper (publicKeySHA_pcEven s seed call geometry bytes)
  have reach : ScopedSeedPhase (publicKeyScope s) sha opened := seedWrapper_finalEnteredPhase init callUpdate update dispatch
  have perm (p : Addr) : sha.mem.perm p = s.mem.perm p := by
    exact (congrArg (fun q : CPU => q.mem.perm p) (hashEntry_eq s)).trans (execute_perm _ _ _)
  have access := rights.preserved perm
  have setup := publicKeyExpandPrefix_fromCaller s call.expand
  have final := seedPhase_keepsUnwritable reach access p (by rw [perm]; exact held)
  obtain ⟨_, original⟩ := rootStub_replay s call.expand.entry
  have keep := replay_keepsUnwritable original p held
  have before : ((expand.mem.perm p).w && !(expand.mem.perm p).x) = false := by
    rw [show expand.mem.perm p = s.mem.perm p from
      (congrArg (fun q : CPU => q.mem.perm p) (expandEntry_exec s)).trans (execute_perm _ _ _)]
    exact held
  have seeded := expandPrefix_keepsUnwritable expand setup p before
  exact final.trans (seeded.trans keep)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem publicKeySHA_finalEnteredConstantWords (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (updateText : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalText : CallerText finalImage (s.pc - 2560#64) 310 s)
    (words : ∀ i : Fin 80, s.mem.read64 ((literalRegion .rvLinux s.pc .roundConstants).base + wordOffset i.val) =
      Crypto.Reference.SHA512Block.roundConstant i) :
    let opened := seedFinalizeEntered (seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s)))
    ∀ i : Fin 80, opened.mem.read64 (seedCompressorTable opened + wordOffset i.val) =
      Crypto.Reference.SHA512Block.roundConstant i := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let opened := seedFinalizeEntered (seedWrapperFinalEntry sha)
  have shape := (publicKeySHA_finalLayout s seed call geometry rights bytes).2
  change ∀ i : Fin 80, opened.mem.read64 (seedCompressorTable opened + wordOffset i.val) =
    Crypto.Reference.SHA512Block.roundConstant i
  intro i
  rw [show seedCompressorTable opened = _ from shape.table, ← words i]
  apply read64_eq_of_cells
  intro j
  let p := (literalRegion .rvLinux s.pc .roundConstants).base + wordOffset i.val + BitVec.ofNat 64 j.val
  have fixed : (literalRegion .rvLinux s.pc .roundConstants).Contains p := by
    have bound : 8 * i.val + j.val < 640 := by have hi := i.isLt; have hj := j.isLt; omega
    have eq : p = (literalRegion .rvLinux s.pc .roundConstants).base + BitVec.ofNat 64 (8 * i.val + j.val) := by
      change _ + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [eq]
    exact caller_region_contains_offset _ (geometry.literalExtent .roundConstants) _ bound
  have held : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
    cases writable : ((s.mem.perm p).w && !(s.mem.perm p).x)
    · rfl
    · exact (geometry.separates p (.inr (.inl ⟨.roundConstants, fixed⟩)) (rights.write p writable)).elim
  exact publicKeySHA_finalEntered_keepsUnwritable s seed call geometry rights bytes updateText stackRead finalText p held

end Crypto.Ed25519.PublicKey.RISCV64
