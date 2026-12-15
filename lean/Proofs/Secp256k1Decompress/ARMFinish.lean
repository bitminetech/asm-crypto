import Proofs.Secp256k1Decompress.ARMReturn

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open EthLib.Base.ByteOrder (toBE)

def done (s : State) := runDecoded endCode s
def endTrace (s : State) := Crypto.HMACSHA256.ARM64.decodedEvents endCode s

structure Done (s t : State) : Prop where
  status : t.readReg64 .x0 = 0#64
  pc : t.pc = s.pc + 4#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = .Running

open Arm64

theorem done_effect (s : State) (live : s.status = .Running) : Done s (done s) := by
  constructor <;> simp (config := {decide := true}) [done,endCode,runDecoded,execInstWithSvc,execMoveWide,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,Reg.x0,State.advancePC,live]

theorem Invocation.end_path {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u) (p : Positioned base s u (pastStore true)) :
    LinkedExecution (imagesAt base) u (endTrace u) (done u) ∧ Done u (done u) := by
  have d := done_effect u p.live
  exact ⟨c.block path (off := 144) (ops := endCode) (by decide +kernel)
    p.pc d.live,d⟩

attribute [local irreducible] agrees matchesOutput LiftX.lift reference inputBytes

theorem Invocation.success {base : BitVec 64} {s : State} (c : Invocation base s) {u v w z : State} {q : PointMul.Point}
    (ok : LiftX.lift (inputBytes s) = some q)
    (r : Converted base s u (coordinates q)) (x : Stored base s u v false)
    (y : Stored base s v w true) (d : Done w z) : Result base s z := by
  have outside (p : BitVec 64) (h : ¬(outputBuffer s).Contains p) :
      z.mem.cells p = u.mem.cells p := by
    rw [d.memory]
    exact (y.outside p (mt (c.written_inside true p) h)).trans
      (x.outside p (mt (c.written_inside false p) h))
  refine ⟨d.stack.trans y.pos.stack,?_,?_,?_,?_,d.live⟩
  · rw [d.pc,y.pos.pc,BitVec.add_assoc]; rfl
  · intro p h k; exact (outside p k).trans (r.frame p h)
  · intro p h
    exact (outside p (fun hit => c.stackOutput p ⟨c.saved_inside p h,hit⟩)).trans (r.saved p h)
  · simp only [agrees,reference_eq,ok,Option.map_some,matchesOutput,d.memory]
    exact ⟨d.status,c.both_coordinates r x y⟩

def serialized (u : State) := done (store true (store false u))
def serializeTrace (u : State) :=
  (storeTrace false u ++ storeTrace true (store false u)) ++ endTrace (store true (store false u))

theorem Invocation.write_output {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr} {q : PointMul.Point}
    (path : LinkedExecution (imagesAt base) s tr u) (ok : LiftX.lift (inputBytes s) = some q)
    (r : Converted base s u (coordinates q)) :
    LinkedExecution (imagesAt base) u (serializeTrace u) (serialized u) ∧ Result base s (serialized u) := by
  obtain ⟨a,x⟩ := c.write_path path false ⟨r.pc,r.stack,r.destination,r.live⟩
  obtain ⟨b,y⟩ := c.write_path (path.append a) true x.pos
  obtain ⟨e,d⟩ := c.end_path (path.append (a.append b)) y.pos
  exact ⟨(a.append b).append e,c.success ok r x y d⟩

end Crypto.Secp256k1.Decompress.ARM64
