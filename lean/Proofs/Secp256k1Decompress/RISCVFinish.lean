import Proofs.Secp256k1Decompress.RISCVReturn

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute observations DataGrants dataGrants_append)
open Crypto.RISCV64 (Reg Access)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open EthLib.Base.ByteOrder (toBE)

def done (s : CPU) := execute endCode s
def endTrace (s : CPU) := observations endCode s

structure Done (s t : CPU) : Prop where
  status : t.reg 10 = 0#64
  pc : t.pc = s.pc + 2#64
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem

theorem done_effect (s : CPU) : Done s (done s) := by
  constructor <;> simp (config := {decide := true}) [done,endCode,execute,Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.reg,CPU.advance,CPU.put]

theorem Invocation.end_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u) (p : Positioned base s u (pastStore true)) :
    Replay (imagesAt base) u (endTrace u) (done u) ∧ Done u (done u) := by
  have d := done_effect u
  exact ⟨c.emit_block path (off := 580) (ops := endCode) (by decide +kernel)
    p.pc ⟨rfl,trivial⟩,d⟩

attribute [local irreducible] agrees matchesOutput LiftX.lift reference inputBytes

theorem Invocation.success {base : BitVec 64} {s : CPU} (c : Invocation base s) {u v w z : CPU} {q : PointMul.Point}
    (ok : LiftX.lift (inputBytes s) = some q)
    (r : Converted base s u (coordinates q)) (x : Stored base s u v false)
    (y : Stored base s v w true) (d : Done w z) : Result base s z := by
  have outside (p : BitVec 64) (h : ¬(outputBuffer s).Contains p) :
      z.mem.cells p = u.mem.cells p := by
    rw [d.memory]
    exact (y.outside p (mt (c.written_inside true p) h)).trans
      (x.outside p (mt (c.written_inside false p) h))
  refine ⟨d.stack.trans y.pos.stack,?_,?_,?_,?_⟩
  · rw [d.pc,y.pos.pc,BitVec.add_assoc]; rfl
  · intro p h k; exact (outside p k).trans (r.frame p h)
  · intro p h
    exact (outside p (fun hit => c.stackOutput p ⟨c.saved_inside p h,hit⟩)).trans (r.saved p h)
  · simp only [agrees,reference_eq,ok,Option.map_some,matchesOutput,d.memory]
    exact ⟨d.status,c.both_coordinates r x y⟩

def serialized (u : CPU) := done (store true (store false u))
def serializeTrace (u : CPU) :=
  (storeTrace false u ++ storeTrace true (store false u)) ++ endTrace (store true (store false u))

theorem Invocation.write_output {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr} {q : PointMul.Point}
    (path : Replay (imagesAt base) s tr u) (ok : LiftX.lift (inputBytes s) = some q)
    (r : Converted base s u (coordinates q)) :
    Replay (imagesAt base) u (serializeTrace u) (serialized u) ∧ Result base s (serialized u) := by
  obtain ⟨a,x⟩ := c.write_path path false ⟨r.pc,r.stack,r.destination⟩
  obtain ⟨b,y⟩ := c.write_path (path.append a) true x.pos
  obtain ⟨e,d⟩ := c.end_path (path.append (a.append b)) y.pos
  exact ⟨(a.append b).append e,c.success ok r x y d⟩

end Crypto.Secp256k1.Decompress.RISCV64
