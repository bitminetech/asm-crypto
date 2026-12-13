import Proofs.Ed25519Verify.RISCV64ReadResources

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointDecode.RISCV64 (inputArea CallerGeometry SamePublic referenceEncoding)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PointEncode.RISCV64 (heldField)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure KeyInput (base : Addr) (scope : BorrowScope) (root : CPU) (text : Region) : Prop where
  caller : CallerInput base scope root text
  decoder : DecoderImages (base + 0xe90#64) scope root text
  key : ReadArea scope root (inputArea root)
  keyAligned : (root.reg 10#5).toNat % 8 = 0
  keyStack : (rootFrame root).Disjoint (inputArea root)
  keyFlag : (flagArea root).Disjoint (inputArea root)
  flagText : (flagArea root).Disjoint text
  flag : WriteArea scope root (flagArea root)
  flagStack : (flagArea root).Disjoint (rootFrame root)

theorem KeyInput.codeReadonly {base scope root text} (q : KeyInput base scope root text)
    (p : Addr) (ht : text.Contains p) : ¬(proofScope root scope).exclusive p :=
  fun h => h.elim (fun f => q.caller.codeApart p ⟨f, ht⟩) (fun f => q.flagText p ⟨f, ht⟩)

theorem KeyInput.keyReadonly {base scope root text} (q : KeyInput base scope root text)
    (p : Addr) (hk : (inputArea root).Contains p) : ¬(proofScope root scope).exclusive p :=
  fun h => h.elim (fun f => q.keyStack p ⟨f, hk⟩) (fun f => q.keyFlag p ⟨f, hk⟩)

private theorem readProof {scope : BorrowScope} {root : CPU} {r : Region} (h : ReadArea scope root r) :
    ReadArea (proofScope root scope) root r :=
  ⟨h.ram, fun p hit => .inl (h.holds p hit), h.read⟩

private theorem decodeProof {base scope root text} (h : DecoderImages base scope root text) :
    DecoderImages base (proofScope root scope) root text :=
  ⟨h.linked, h.codeInside, h.codeRAM, fun p hit => .inl (h.codeHeld p hit),
    fun o valid => readProof (h.literals o valid), h.literalInside, h.exactLiterals⟩

theorem prefixSaved {base scope root text out} (c : CallerInput base scope root text)
    (memory : ∀ p, scope.protected p → out.mem.read8 p = (entered root).mem.read8 p) : Saved root out := by
  intro i
  have area : RAMWindow (savedArea root).base 104 := by
    rw [← savedSlice]
    exact c.frame.offset (by decide) (by decide)
  have included : ∀ p, (savedArea root).Contains p → (rootFrame root).Contains p := by
    rw [← savedSlice]
    exact Crypto.HMACSHA256.regionSlice_inside _ 1888 104 c.frame.noWrap (by change _ ≤ 2000; decide)
  let address := savedBase root + BitVec.ofNat 64 (8 * i.val)
  have byte (j : Nat) (hj : j < 8) : out.mem.read8 (address + BitVec.ofNat 64 j) =
      (entered root).mem.read8 (address + BitVec.ofNat 64 j) := by
    dsimp only [address]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact memory _ (.inr (c.ownsStack _ (included _ (caller_region_contains_offset (savedArea root) area.noWrap _ (by
      change 8 * i.val + j < 104
      have := i.isLt
      omega)))))
  have equal : out.mem.read64 address = (entered root).mem.read64 address := by
    simp only [Arm64.Memory.read64, show address + 0#64 = address from BitVec.add_zero address,
      show out.mem.read8 address = (entered root).mem.read8 address from by simpa only [BitVec.add_zero] using byte 0 (by decide),
      byte 1 (by decide), byte 2 (by decide), byte 3 (by decide), byte 4 (by decide),
      byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]
  change out.mem.read64 address = _
  rw [equal, (entry_effect root).2]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

attribute [local irreducible] fieldAt entered

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem decode_prefix {base scope root text}
    (q : KeyInput base scope root text) (env : Environment scope) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m root) :
    ∃ next mid s,
      Progress scope env tick m root (observePolyCode save root ++ observePolyCode decoderDispatch mid) next s ∧
      DecodeEntry base root s ∧ mid.pc = base + 56#64 ∧ Saved root s ∧
      CallerGeometry (base + 0xe90#64) (decoderScope (base + 0xe90#64) s) s ∧
      Contained (decoderScope (base + 0xe90#64) s) scope ∧
      fieldAt s (s.reg 10#5) = fieldAt root (root.reg 10#5) ∧
      (∀ p, scope.protected p → ¬(rootFrame root).Contains p → s.mem.cells p = root.mem.cells p) := by
  let proof : BorrowScope := ⟨scope.protected, (rootFrame root).Contains⟩
  have admits : Contained proof scope :=
    ⟨fun p h => h.elim id (fun h => .inr (q.caller.ownsStack p h)), q.caller.ownsStack⟩
  have narrowCaller : CallerInput base proof root text :=
    ⟨q.caller.pc, q.caller.aligned, q.caller.stackAlign, q.caller.space, q.caller.frame, fun _ h => h,
      q.caller.stackRead, q.caller.stackWrite, q.caller.image, fun p h => .inl (q.caller.holds p h),
      q.caller.wrapper, q.caller.codeApart⟩
  let narrowed := admits.environment env 0
  obtain ⟨next, mid, s, pre, abi, midPC, memory⟩ :=
    entry_prefix narrowCaller (fun p h hit => q.caller.codeApart p ⟨hit, q.caller.wrapper p h⟩)
      narrowed tick m board state
  have runnable : Progress scope env tick m root (observePolyCode save root ++ observePolyCode decoderDispatch mid) next s := by
    refine ⟨?_, pre.state, pre.system, fun e h a ha => admits.access (pre.access e h a ha)⟩
    simpa only [Nat.zero_add] using admits.embed env 0 pre.ran
  let stack : RootStack root root := ⟨q.caller.frame, q.caller.stackAlign, q.caller.space, q.caller.stackRead, q.caller.stackWrite⟩
  have current := stack.advance pre (fun p h => .inr h)
  have pointer : inputArea s = inputArea root := by unfold inputArea; rw [abi.key]
  have originalKey : ReadArea proof root (inputArea root) :=
    ⟨q.key.ram, fun p h => .inl (q.key.holds p h), q.key.read⟩
  have input := originalKey.advance pre
  have bytes : fieldAt s (s.reg 10#5) = fieldAt root (root.reg 10#5) := by
    rw [abi.key]
    exact heldField (region := inputArea root) (s := s) (t := root) q.key.ram.noWrap rfl
      (originalKey.kept pre (fun p h hit => q.keyStack p ⟨hit, h⟩))
  have read : ReadArea proof s (inputArea s) := pointer.symm ▸ input
  have keyAlign : (inputArea s).base.toNat % 8 = 0 := by rw [pointer]; exact q.keyAligned
  have separate : (rootFrame root).Disjoint (inputArea s) := pointer.symm ▸ q.keyStack
  have codeAlign : (base + 0xe90#64).toNat % 8 = 0 := by
    have a := q.caller.aligned
    bv_omega
  have originalImages : DecoderImages (base + 0xe90#64) proof root text :=
    ⟨q.decoder.linked, q.decoder.codeInside, q.decoder.codeRAM, fun p h => .inl (q.decoder.codeHeld p h),
      fun o h => ⟨(q.decoder.literals o h).ram, fun p hit => .inl ((q.decoder.literals o h).holds p hit),
        (q.decoder.literals o h).read⟩, q.decoder.literalInside, q.decoder.exactLiterals⟩
  obtain ⟨geometry, within⟩ := decoder_geometry (scope := proof) current.ram current.readable current.writable
    (fun _ h => h) current.enough current.aligned abi.stack abi.output codeAlign
    read keyAlign separate q.caller.codeApart (originalImages.advance pre (fun p h hit => q.caller.codeApart p ⟨hit, h⟩))
  refine ⟨next, mid, s, runnable, abi, midPC, prefixSaved narrowCaller memory,
    geometry, ⟨fun p h => admits.1 p (within.1 p h), fun p h => admits.2 p (within.2 p h)⟩, bytes, ?_⟩
  intro p h outside
  exact pre.ran.keepsCell (.inl h) (fun e he a ha hit => outside ((pre.access e he a ha).2.1 p hit))

end Crypto.Ed25519.Verify.RISCV64
