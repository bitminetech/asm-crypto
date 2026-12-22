import Proofs.Secp256k1Sign.RISCVSeedGrant

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 27000
set_option maxHeartbeats 4500000


attribute [local irreducible] runOps

structure SourceReads (m : Memory) (pool : Addr) : Prop where
  square : Readable m (pool + 176#64)
  x : Readable m (pool + 208#64)
  y : Readable m (pool + 240#64)
  z : Readable m (pool + 40#64)

def PreservesAccess (s t : CPU) : Prop :=
  ∀ a : Access, a.permitted s.mem = true → a.permitted t.mem = true

variable {s t u : CPU} {base : Addr}

theorem PreservesAccess.run (s : CPU) (ops : List Op) : PreservesAccess s (runOps ops s) :=
  still_permitted ops s

theorem PreservesAccess.then_run (h : PreservesAccess s t) (ops : List Op) :
    PreservesAccess s (runOps ops t) := fun a ha => still_permitted ops t a (h a ha)

theorem PreservesAccess.copy (s : CPU) (n : Nat) : PreservesAccess s (keyState s n) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact ih.then_run keyCode

theorem PreservesAccess.readable (h : PreservesAccess s t) {p} (a : Readable s.mem p) :
    Readable t.mem p := fun i => h _ (a i)

theorem PreservesAccess.writes (h : PreservesAccess s t) (stack : t.reg 2 = s.reg 2)
    (w : SeedWrites s) : SeedWrites t := by
  constructor
  · intro n al fit
    rw [stack];exact h _ (w.dword n al fit)
  · intro n fit
    rw [stack];exact h _ (w.byte n fit)

theorem constant_grants (pc : s.pc = base + 1190#64)
    (pool : s.reg 25 = primePool base + 104#64)
    (read : SourceReads s.mem (primePool base)) (wr : SeedWrites s) :
    DataGrants constantsCode s := by
  have u : OneReady s (phase1 s) := one_effect s
  have v : LiteralLoaded .square (phase1 s) (phase2 s) :=
    literal_effect .square _
  have w : LiteralLoaded .x (phase2 s) (phase3 s) :=
    literal_effect .x _
  have x : LiteralLoaded .y (phase3 s) (phase4 s) :=
    literal_effect .y _
  have y : LiteralLoaded .z (phase4 s) (phase5 s) :=
    literal_effect .z _
  have a0 : literalPtr (phase1 s) .square = primePool base + 176#64 := by
    have ptr : (phase1 s).reg 25 = primePool base + 104#64 := (u.saved 25 (by decide)).trans pool
    change (phase1 s).reg 25 + 72#64 = _
    rw [ptr,BitVec.add_assoc]
    rfl
  have b0 : literalPtr (phase2 s) .x = primePool base + 208#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have c0 : literalPtr (phase3 s) .y = primePool base + 240#64 := by
    change (phase3 s).reg 6 + 32#64 = _
    rw [w.next rfl]
    simp [literalBase,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have d0 : literalPtr (phase4 s) .z = primePool base + 40#64 := by
    simp [literalPtr,literalBase,Literal.delta,Literal.src,x.pc,w.pc,v.pc,u.pc,literalSize,pc,primePool,BitVec.add_assoc]
  have wa : SeedWrites (phase1 s) := wr.next storeOne u.stack
  have wb : SeedWrites (phase2 s) := wa.next (loadLiteral .square) v.stack
  have wc : SeedWrites (phase3 s) := wb.next (loadLiteral .x) w.stack
  have wd : SeedWrites (phase4 s) := wc.next (loadLiteral .y) x.stack
  have we : SeedWrites (phase5 s) := wd.next (loadLiteral .z) y.stack
  have pa : PreservesAccess s (phase1 s) := .run s storeOne
  have pb : PreservesAccess s (phase2 s) := pa.then_run (loadLiteral .square)
  have pc' : PreservesAccess s (phase3 s) := pb.then_run (loadLiteral .x)
  have pd : PreservesAccess s (phase4 s) := pc'.then_run (loadLiteral .y)
  simp only [constantsCode,dataGrants_append,run_append]
  exact ⟨⟨⟨⟨⟨one_grants wr,literal_grants .square wa (pa.readable (a0.symm ▸ read.square))⟩,
    literal_grants .x wb (pb.readable (b0.symm ▸ read.x))⟩,
    literal_grants .y wc (pc'.readable (c0.symm ▸ read.y))⟩,
    literal_grants .z wd (pd.readable (d0.symm ▸ read.z))⟩,header_grants we⟩

theorem SeedRead.key_access (h : SeedRead base s) (w : SeedWrites (thirdState s)) :
    KeyAccess (thirdState s) := by
  have e : SeedWrite.Written (scalarState s) (secondState s) := SeedWrite.emit_effect _
  have p : SeedPadded (secondState s) (thirdState s) := pad_effect _
  have path : PreservesAccess s (thirdState s) :=
    ((PreservesAccess.run s seedScalarSetup).then_run SeedWrite.emit).then_run seedPad
  constructor
  · intro i hi
    rw [p.saved 9 (by decide),e.saved 9 (by decide),h.inputs.scalars.key]
    apply path
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.keyRead i hi
  · intro i hi
    rw [keyDest,BitVec.add_assoc,← BitVec.ofNat_add]
    exact w.byte (121 + i) (by omega)

theorem SeedRead.grants (h : SeedRead base s)
    (pc : s.pc = base + 460#64) (pool : s.reg 25 = primePool base + 104#64)
    (read : SourceReads s.mem (primePool base)) : InitialGrants s := by
  have f : Digested (privateState s) (digestState s) := digest_effect h.digest
  have p := h.inputs.scalars
  have q : SeedWrite.Written (scalarState s) (secondState s) := SeedWrite.emit_effect _
  have o : SeedPadded (secondState s) (thirdState s) := pad_effect _
  have m := material_effect h.inputs
  have pre : PreservesAccess s (privateState s) := .run s (storeWords 424 2 2)
  have dig : PreservesAccess s (digestState s) := pre.then_run digestCode
  have wd := dig.writes (by rw [f.stack,CPU.reg,h.store.saved]; rfl) h.writes
  have wp := h.writes.next seedScalarSetup p.stack
  have wq := wp.next SeedWrite.emit (q.saved 2 (by decide))
  have wo := wq.next seedPad o.stack
  have path : PreservesAccess s (materialState s) := by
    have a : PreservesAccess s (thirdState s) :=
      ((PreservesAccess.run s seedScalarSetup).then_run SeedWrite.emit).then_run seedPad
    exact fun z hz => PreservesAccess.copy (thirdState s) 32 z (a z hz)
  refine ⟨h.context.scalar.write_slot 424 (by decide) (by decide),?_,?_,?_,h.key_access wo,?_⟩
  · intro i hi
    have ptr : Source.hash.address (privateState s) = s.reg 18 := by
      simp [Source.address,Source.base,Source.off,CPU.reg,h.store.saved]
    rw [ptr]
    apply pre
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.hashRead i hi
  · have ptr : (privateState s).reg 25 = s.reg 25 := by rw [CPU.reg,h.store.saved];rfl
    rw [ptr]
    exact pre.readable h.context.scalar.read_pool
  · have eq : runOps (storeWords 456 2 2) (digestState s) = scalarState s := by
      rw [scalarState,seedScalarSetup,run_append,run_append]; rfl
    simp only [seedBlock,dataGrants_append,run_append,eq]
    exact ⟨⟨store_grants _ _ _ (wd.block 456 (by decide) (by decide)),
      SeedWrite.emit_grants _ (fun j => wp.byte _ (by omega))⟩,rfl,trivial⟩
  · exact constant_grants (by rw [m.pc,pc,BitVec.add_assoc];rfl) (m.pool.trans pool)
      ⟨path.readable read.square,path.readable read.x,path.readable read.y,path.readable read.z⟩
      (path.writes m.stack h.writes)

end Crypto.Secp256k1.Sign.RISCV64
