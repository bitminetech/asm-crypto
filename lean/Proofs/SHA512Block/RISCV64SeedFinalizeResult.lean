import Proofs.SHA512Block.RISCV64SeedFinalizeSail

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Reference.SHA512Block (hashSeed seedBlock initial roundConstant)

def seedCompressorTable (s : CPU) : Addr := s.pc + 292#64 + 0x600#64

structure SeedFinalizeInput (s : CPU) (seed : Vector UInt8 32) : Prop where
  count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64
  copied : SeedPrefixAvailable s seed
  iv : inputHash s = initial
  aligned : s.pc.toNat % 2 = 0
  inputDisjoint : ∀ i < 128, outsideFrame s (seedBuffer s + BitVec.ofNat 64 i)
  hashDisjoint : ∀ i < 64, outsideFrame s (s.reg 10#5 + BitVec.ofNat 64 i)
  tableDisjoint : ∀ i < 640, outsideFrame s (seedCompressorTable s + BitVec.ofNat 64 i)
  tableImmutable : ∀ i < 640, 128 ≤ (seedCompressorTable s + BitVec.ofNat 64 i - seedBuffer s).toNat
  constants : ∀ i : Fin 80, s.mem.read64 (seedCompressorTable s + wordOffset i.val) = roundConstant i
  outputDisjoint : ∀ i : Fin 8, ∀ j : Fin 8,
    64 ≤ (s.reg 10#5 + wordOffset i.val + BitVec.ofNat 64 j.val - s.reg 11#5).toNat

structure SeedCallView (s prep out : CPU) (seed : Vector UInt8 32) : Prop where
  prepared : PreparedSeed s prep seed
  call : CompressionEntryView prep out
  table : out.pc + 0x600#64 = seedCompressorTable s
  context : out.reg 10#5 = s.reg 10#5
  dst : out.reg 9#5 = s.reg 11#5
  buffer : out.reg 11#5 = seedBuffer s
  stack : out.reg 2#5 = s.reg 2#5
  ra : out.reg 1#5 = s.pc + 204#64

private theorem seedCallView (s : CPU) (seed : Vector UInt8 32) (inv : SeedFinalizeInput s seed) :
    SeedCallView s (seedFinalPrepared s) (seedCompressorEntry s) seed := by
  have prep := seedFinalPrepared_effect s seed inv.count inv.copied
  have call := enterSeedCompressor_effect (seedFinalPrepared s)
  refine ⟨prep, call, ?_, call.context.trans prep.context, call.preservedOutput.trans prep.output,
    call.buffer.trans prep.buffer, call.stack.trans prep.stack, ?_⟩
  · rw [seedCompressorTable, seedCompressorEntry, call.pc, prep.pc, BitVec.add_assoc s.pc]
    rfl
  · rw [seedCompressorEntry, call.returns, prep.pc, BitVec.add_assoc]
    rfl

private theorem call_frame (s prep out : CPU) (seed : Vector UInt8 32) (v : SeedCallView s prep out seed)
    (p : Addr) : outsideFrame out p ↔ outsideFrame s p := by
  simp only [outsideFrame, localBase, Crypto.Poly1305.RISCV64.reservedStack,
    v.stack]

private theorem call_constant (s prep out : CPU) (seed : Vector UInt8 32)
    (v : SeedCallView s prep out seed) (inv : SeedFinalizeInput s seed) (i : Fin 80) :
    out.mem.read64 (out.pc + 0x600#64 + wordOffset i.val) = roundConstant i := by
  rw [v.table, ← inv.constants i, v.call.memory]
  apply read64_eq_of_cells
  intro j
  rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply v.prepared.unchanged
  exact inv.tableImmutable _ (by have := i.isLt; have := j.isLt; omega)

theorem seedCompressor_ready (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput s seed) : OneBlockInput (seedCompressorEntry s) (seedBlock seed) := by
  let out := seedCompressorEntry s
  have v : SeedCallView s (seedFinalPrepared s) out seed := seedCallView s seed inv
  refine ⟨v.call.count, ?_, ?_, ?_, ?_, call_constant s _ out seed v inv, ?_⟩
  · intro i hi
    rw [call_frame s _ out seed v, v.buffer]
    exact inv.inputDisjoint i hi
  · intro i hi
    rw [call_frame s _ out seed v, v.context]
    exact inv.hashDisjoint i hi
  · intro i hi
    rw [call_frame s _ out seed v, v.table]
    exact inv.tableDisjoint i hi
  · intro i
    rw [v.call.memory, v.buffer]
    exact paddedInput_words _ _ seed v.prepared.bytes i
  · rw [v.ra]
    rw [BitVec.toNat_add]
    have aligning := inv.aligned
    change ((s.pc.toNat + 204) % 2^64) % 2 = 0
    omega

private theorem hashCell_away (a : Addr) (i j : Fin 8) :
    128 ≤ (a + wordOffset i.val + BitVec.ofNat 64 j.val - (a + 72#64)).toNat := by
  have numeric : ∀ x y : Fin 8,
      128 ≤ (wordOffset x.val + BitVec.ofNat 64 y.val - 72#64).toNat := by decide +kernel
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm a, BitVec.add_sub_cancel]
  exact numeric i j

private theorem call_iv (s prep out : CPU) (seed : Vector UInt8 32)
    (v : SeedCallView s prep out seed) (inv : SeedFinalizeInput s seed) : inputHash out = initial := by
  rw [← inv.iv]
  have words (i : Fin 8) :
      out.mem.read64 (out.reg 10#5 + wordOffset i.val) =
        s.mem.read64 (s.reg 10#5 + wordOffset i.val) := by
    rw [v.context, v.call.memory]
    apply read64_eq_of_cells
    intro j
    exact v.prepared.unchanged _ (hashCell_away (s.reg 10#5) i j)
  dsimp only [inputHash]
  have a : out.mem.read64 (out.reg 10#5) = s.mem.read64 (s.reg 10#5) := by
    simpa [wordOffset] using words ⟨0, by decide⟩
  have w1 : out.mem.read64 (out.reg 10#5 + 8#64) =
      s.mem.read64 (s.reg 10#5 + 8#64) := words ⟨1, by decide⟩
  have w2 : out.mem.read64 (out.reg 10#5 + 16#64) =
      s.mem.read64 (s.reg 10#5 + 16#64) := words ⟨2, by decide⟩
  have w3 : out.mem.read64 (out.reg 10#5 + 24#64) =
      s.mem.read64 (s.reg 10#5 + 24#64) := words ⟨3, by decide⟩
  have w4 : out.mem.read64 (out.reg 10#5 + 32#64) =
      s.mem.read64 (s.reg 10#5 + 32#64) := words ⟨4, by decide⟩
  have w5 : out.mem.read64 (out.reg 10#5 + 40#64) =
      s.mem.read64 (s.reg 10#5 + 40#64) := words ⟨5, by decide⟩
  have w6 : out.mem.read64 (out.reg 10#5 + 48#64) =
      s.mem.read64 (s.reg 10#5 + 48#64) := words ⟨6, by decide⟩
  have w7 : out.mem.read64 (out.reg 10#5 + 56#64) =
      s.mem.read64 (s.reg 10#5 + 56#64) := words ⟨7, by decide⟩
  rw [a, w1, w2, w3, w4, w5, w6, w7]

private theorem seedDigest_disjoint (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput s seed)
    (compressed : OneBlockResult (seedCompressorEntry s) (seedCompressorReturn s) (seedBlock seed)) :
    DigestDisjoint (seedDigestEntry s) := by
  let entry := seedCompressorEntry s
  let ret := seedCompressorReturn s
  have v : SeedCallView s (seedFinalPrepared s) entry seed := seedCallView s seed inv
  have reset := digestReset_effect ret
  have ctx : ret.reg 8#5 = entry.reg 8#5 := compressed.saved ⟨1, by decide⟩
  have dst : ret.reg 9#5 = entry.reg 9#5 := compressed.saved ⟨2, by decide⟩
  intro i j
  unfold hashSlot seedDigestEntry
  rw [reset.context, reset.destination, ctx, dst, v.dst, v.call.preservedContext, v.prepared.context]
  exact inv.outputDisjoint i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedFinalBody_reference (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput s seed) :
    (∀ i : Fin 64, (seedFinalBody s).mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) =
      (hashSeed seed)[i.val].toBitVec) ∧
      (seedFinalBody s).reg 2#5 = s.reg 2#5 ∧ (seedFinalBody s).pc = s.pc + 248#64 := by
  let entry := seedCompressorEntry s
  let ret := seedCompressorReturn s
  have v : SeedCallView s (seedFinalPrepared s) entry seed := seedCallView s seed inv
  have result : OneBlockResult entry ret (seedBlock seed) :=
    runOneBlock_result entry _ (seedCompressor_ready s seed inv)
  have body := emitAfterCompression entry ret (seedBlock seed) result
    (v.call.preservedContext.trans v.call.context.symm) (seedDigest_disjoint s seed inv result)
  refine ⟨?_, body.2.1.trans v.stack, ?_⟩
  · rw [v.dst, call_iv s _ entry seed v inv] at body
    exact body.1
  · have pc : (seedFinalBody s).pc = entry.reg 1#5 + 44#64 := body.2.2
    rw [pc, v.ra, BitVec.add_assoc]
    rfl

private theorem finalOutside_of_views (s prep entry ret : CPU) (seed : Vector UInt8 32)
    (v : SeedCallView s prep entry seed)
    (c : OneBlockResult entry ret (seedBlock seed))
    (dst : DigestDisjoint (Crypto.Poly1305.RISCV64.execute digestReset ret))
    (p : Addr) (frame : outsideFrame s p) (buffer : 128 ≤ (p - seedBuffer s).toNat)
    (hash : 64 ≤ (p - s.reg 10#5).toNat) (output : 64 ≤ (p - s.reg 11#5).toNat) :
    (emitDigest (Crypto.Poly1305.RISCV64.execute digestReset ret) 8).mem.cells p = s.mem.cells p := by
  have outside := emitAfterCompression_outside entry ret _ c dst p
    ((call_frame s prep entry seed v p).mpr frame) (by rw [v.context]; exact hash) (by rw [v.dst]; exact output)
  rw [outside, v.call.memory]
  exact v.prepared.unchanged p buffer

attribute [local irreducible] seedFinalPrepared runOneBlock emitDigest

private theorem seedFinalBody_eq (s : CPU) :
    seedFinalBody s = emitDigest (Crypto.Poly1305.RISCV64.execute digestReset (seedCompressorReturn s)) 8 := rfl

private theorem transportCell (a b : CPU) (baseline : Arm64.Memory) (p : Addr)
    (exec : a = b) (kept : b.mem.cells p = baseline.cells p) :
    a.mem.cells p = baseline.cells p := by
  rw [exec]
  exact kept

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedFinalBody_outside (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedFinalizeInput s seed) (p : Addr) (frame : outsideFrame s p)
    (buffer : 128 ≤ (p - seedBuffer s).toNat)
    (hash : 64 ≤ (p - s.reg 10#5).toNat) (output : 64 ≤ (p - s.reg 11#5).toNat) :
    (seedFinalBody s).mem.cells p = s.mem.cells p := by
  let entry := seedCompressorEntry s
  let ret := seedCompressorReturn s
  have result : OneBlockResult entry ret (seedBlock seed) :=
    runOneBlock_result entry (seedBlock seed) (seedCompressor_ready s seed inv)
  have cell : (emitDigest (Crypto.Poly1305.RISCV64.execute digestReset ret) 8).mem.cells p =
      s.mem.cells p :=
    finalOutside_of_views s (seedFinalPrepared s) entry ret seed
      (seedCallView s seed inv) result (seedDigest_disjoint s seed inv result)
      p frame buffer hash output
  exact transportCell (seedFinalBody s) (emitDigest (Crypto.Poly1305.RISCV64.execute digestReset ret) 8)
    s.mem p (seedFinalBody_eq s) cell

end Crypto.SHA512Block.RISCV64
