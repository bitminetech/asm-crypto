import Proofs.Secp256k1Sign.X86SeedGrant

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Baseline (Authority)
open ECDH.X86_64 (DataGrants data_grants_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (dataEvents DataPermitted data_grants_of_events localAccesses loadWord execute_append)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000


attribute [local irreducible] runOps

structure SourceReads (a : Authority) (pool : Val) : Prop where
  square : Allowed a false (pool + 176#64)
  x : Allowed a false (pool + 208#64)
  y : Allowed a false (pool + 240#64)
  z : Allowed a false (pool + 40#64)

variable {fast os base a} {s : Cpu}

theorem constant_grants (pc : s.rip = base + 365#64)
    (pool : s.regs.get .r15 = primePool base + 104#64) (live : s.ms = none)
    (read : SourceReads a (primePool base)) (wr : SeedWrites a (s.regs.get .rsp)) :
    DataGrants a constantsCode s := by
  have u : OneReady s (phase1 s) := one_effect s live
  have v : LiteralLoaded .square (phase1 s) (phase2 s) :=
    literal_effect .square _ u.live
  have w : LiteralLoaded .x (phase2 s) (phase3 s) :=
    literal_effect .x _ v.live
  have x : LiteralLoaded .y (phase3 s) (phase4 s) :=
    literal_effect .y _ w.live
  have y : LiteralLoaded .z (phase4 s) (phase5 s) :=
    literal_effect .z _ x.live
  have a0 : literalPtr (phase1 s) .square = primePool base + 176#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,u.regs,pool,BitVec.add_assoc]
  have b0 : literalPtr (phase2 s) .x = primePool base + 208#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have c0 : literalPtr (phase3 s) .y = primePool base + 240#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,w.next rfl,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have d0 : literalPtr (phase4 s) .z = primePool base + 40#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,x.pc,w.pc,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have wa : SeedWrites a ((phase1 s).regs.get .rsp) := u.stack.symm ▸ wr
  have wb : SeedWrites a ((phase2 s).regs.get .rsp) := v.stack.symm ▸ wa
  have wc : SeedWrites a ((phase3 s).regs.get .rsp) := w.stack.symm ▸ wb
  have wd : SeedWrites a ((phase4 s).regs.get .rsp) := x.stack.symm ▸ wc
  have we : SeedWrites a ((phase5 s).regs.get .rsp) := y.stack.symm ▸ wd
  simp only [constantsCode,data_grants_append,execute_append]
  exact ⟨⟨⟨⟨⟨one_grants live wr,literal_grants .square u.live wa (a0.symm ▸ read.square)⟩,
    literal_grants .x v.live wb (b0.symm ▸ read.x)⟩,literal_grants .y w.live wc (c0.symm ▸ read.y)⟩,
    literal_grants .z x.live wd (d0.symm ▸ read.z)⟩,header_grants y.live we⟩

theorem SeedRead.grants (h : SeedRead fast os base a s)
    (pc : s.rip = base + 117#64) (pool : s.regs.get .r15 = primePool base + 104#64)
    (read : SourceReads a (primePool base)) :
    InitialGrants a s := by
  have f : Digested (privateState s) (digestState s) := digest_effect h.digest
  have p := h.inputs.scalars
  have q : SeedPadded (scalarState s) (secondState s) := pad_effect _ p.live
  have o : SeedWrite.Written (secondState s) (thirdState s) := SeedWrite.emit_effect _ q.live
  have m := material_effect h.inputs
  have w := h.writes
  have wd : SeedWrites a ((digestState s).regs.get .rsp) := by rw [f.stack,h.store.saved];exact w
  have wp : SeedWrites a ((scalarState s).regs.get .rsp) := by rw [p.stack]; exact w
  have wq : SeedWrites a ((secondState s).regs.get .rsp) := by rw [q.stack]; exact wp
  have wo : SeedWrites a ((thirdState s).regs.get .rsp) := by rw [o.saved .rsp (by decide)];exact wq
  have wm : SeedWrites a ((materialState s).regs.get .rsp) := by rw [m.stack];exact w
  have key : Allowed a false ((thirdState s).regs.get .r12) := by
    rw [o.saved .r12 (by decide),q.saved .r12 (by decide),p.key];exact h.keyRead
  have block := constant_grants (s := materialState s) (by rw [m.pc,pc,BitVec.add_assoc];rfl)
    (m.pool.trans pool) m.live read wm
  refine ⟨w.block 424 (by decide),?_,?_,?_⟩
  · rw [h.store.saved];exact h.hashRead
  · rw [h.store.saved];exact h.context.scalar.read_pool
  · have eq : runOps (storeWords 456) (digestState s) = scalarState s := by
      rw [scalarState,seedScalarSetup,execute_append,execute_append]; rfl
    simp only [seedBlock,data_grants_append,execute_append,eq]
    exact ⟨⟨⟨⟨digest_store_grants f.live wd,pad_grants p.live wp⟩,write_seed_grants q.live wq⟩,
      key_copy_grants o.live wo key⟩,block⟩

end Crypto.Secp256k1.Sign.X86_64
