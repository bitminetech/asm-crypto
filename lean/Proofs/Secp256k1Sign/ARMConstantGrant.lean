import Proofs.Secp256k1Sign.ARMSeedGrant

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State Memory)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead)
open Crypto.ARM64.Imported (runDecoded)
open ECDH.ARM64 (Reads)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] runDecoded

structure SourceReads (m : Memory) (pool : BitVec 64) : Prop where
  square : Reads m (pool + 176#64)
  x : Reads m (pool + 208#64)
  y : Reads m (pool + 240#64)
  z : Reads m (pool + 40#64)

structure Loading (base : BitVec 64) (s t : State) : Prop where
  sources : SourceReads t.mem (primePool base)
  stack : t.sp = s.sp
  permissions : t.mem.perm = s.mem.perm

variable {fast os base a pool} {s t u : State} {m n : Memory}

theorem SourceReads.put (h : SourceReads m pool) {dst words}
    (update : n = writeWords m dst words 4) : SourceReads n pool := by
  subst n
  exact ⟨fun i => writeWords_canRead _ _ _ _ _ _ (h.square i),
    fun i => writeWords_canRead _ _ _ _ _ _ (h.x i),
    fun i => writeWords_canRead _ _ _ _ _ _ (h.y i),
    fun i => writeWords_canRead _ _ _ _ _ _ (h.z i)⟩

theorem Loading.step (h : Loading base s t) {dst words} (stack : u.sp = t.sp)
    (update : u.mem = writeWords t.mem dst words 4) : Loading base s u := by
  refine ⟨h.sources.put update,stack.trans h.stack,?_⟩
  rw [update,← h.permissions]
  funext q
  simp

theorem Loading.block (h : Loading base s t) (seed : SeedRead fast os base a s)
    (off : Nat) (fit : off + 32 ≤ 1000) :
    WriteBlock t.mem (t.sp + BitVec.ofNat 64 off) := by
  rw [h.stack]
  exact block_permission h.permissions (seed.context.scalar.write_slot off fit)

theorem Loading.init (h : Loading base s t) (seed : SeedRead fast os base a s) :
    InitWrites t := by
  have writes (off : Nat) (fit : off + 8 ≤ 1000) :
      t.mem.canWrite (t.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [h.stack,write_permission h.permissions]
    exact seed.write off fit
  refine ⟨?_,?_,
    writes 8 (by decide),writes 16 (by decide),writes 24 (by decide),
    writes 32 (by decide),writes 40 (by decide),writes 48 (by decide),
    writes 64 (by decide),writes 72 (by decide),writes 88 (by decide),
    writes 96 (by decide),writes 104 (by decide),writes 112 (by decide),?_⟩
  · unfold State.spAligned
    rw [h.stack]
    exact seed.context.writes.align
  · simpa using writes 0 (by decide)
  · rw [h.stack,write_permission h.permissions]
    exact seed.context.writes.sep

theorem SeedRead.loading (h : SeedRead fast os base a s)
    (apart : TableApart s.sp (primePool base)) (read : SourceReads s.mem (primePool base)) :
    Loading base s (materialState s) := by
  have p := material_effect h.inputs
  have clear (off : Nat) (fit : off + 32 ≤ 272) : ClearOfLocals (primePool base + BitVec.ofNat 64 off) s.sp := by
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact apart _ (by omega)
  refine ⟨⟨?_,?_,?_,?_⟩,p.stack,p.placed.perm⟩
  · exact read_locals p.placed.outside (clear 176 (by decide)) read.square
  · exact read_locals p.placed.outside (clear 208 (by decide)) read.x
  · exact read_locals p.placed.outside (clear 240 (by decide)) read.y
  · exact read_locals p.placed.outside (clear 40 (by decide)) read.z

theorem Loading.constants (seed : SeedRead fast os base a s) (h : Loading base s t)
    (pc : t.pc = base + 264#64) (pool : t.readReg64 .x26 = primePool base + 104#64)
    (live : t.status = .Running) : ConstantAccess t := by
  have one := h.block seed 936 (by decide)
  have u : OneReady t (phase1 t) := one_effect t one
  have l₁ := h.step u.stack (dst := t.sp + 936#64) (words := oneWord) u.memory
  have a0 : literalPtr (phase1 t) .square = primePool base + 176#64 := by
    have ptr : (phase1 t).readReg64 .x26 = primePool base + 104#64 := (u.saved 26 (by decide)).trans pool
    change (phase1 t).readReg64 .x26 + 72#64 = _
    rw [ptr,BitVec.add_assoc]; rfl
  have r0 : Reads (phase1 t).mem (literalPtr (phase1 t) .square) := by
    rw [a0]; exact l₁.sources.square
  have w0 := l₁.block seed 968 (by decide)
  have v : LiteralLoaded .square (phase1 t) (phase2 t) := literal_effect .square _ r0 w0
  have l₂ := l₁.step v.stack v.memory
  have b0 : literalPtr (phase2 t) .x = primePool base + 208#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have r1 : Reads (phase2 t).mem (literalPtr (phase2 t) .x) := by
    rw [b0]; exact l₂.sources.x
  have w1 := l₂.block seed 520 (by decide)
  have w : LiteralLoaded .x (phase2 t) (phase3 t) := literal_effect .x _ r1 w1
  have l₃ := l₂.step w.stack w.memory
  have c0 : literalPtr (phase3 t) .y = primePool base + 240#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,w.next rfl,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have r2 : Reads (phase3 t).mem (literalPtr (phase3 t) .y) := by
    rw [c0]; exact l₃.sources.y
  have w2 := l₃.block seed 552 (by decide)
  have x : LiteralLoaded .y (phase3 t) (phase4 t) := literal_effect .y _ r2 w2
  have l₄ := l₃.step x.stack x.memory
  have d0 : literalPtr (phase4 t) .z = primePool base + 40#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,x.pc,w.pc,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have r3 : Reads (phase4 t).mem (literalPtr (phase4 t) .z) := by
    rw [d0]; exact l₄.sources.z
  have w3 := l₄.block seed 584 (by decide)
  have y : LiteralLoaded .z (phase4 t) (phase5 t) := literal_effect .z _ r3 w3
  have l₅ := l₄.step y.stack y.memory
  exact ⟨live,one,r0,w0,r1,w1,r2,w2,r3,w3,l₅.init seed⟩

theorem SeedRead.constants (h : SeedRead fast os base a s)
    (pc : s.pc = base + 124#64) (pool : s.readReg64 .x26 = primePool base + 104#64)
    (apart : TableApart s.sp (primePool base)) (read : SourceReads s.mem (primePool base)) :
    ConstantAccess (materialState s) := by
  have p := material_effect h.inputs
  exact Loading.constants h (h.loading apart read) (by rw [p.pc,pc,BitVec.add_assoc]; rfl)
    (p.pool.trans pool) p.live

end Crypto.Secp256k1.Sign.ARM64
