import Proofs.Secp256k1Decompress.ARMFront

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
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (PublicFlow fixedRegisters paired_flow checkedFlow operations)
open Crypto.P256.PointLoad.ARM64 (compareModulus)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append frameEnterEvents saveCode save_code_events enter_code
  enteredState)
open Crypto.Poly1305.ARM64 (callerEnter subImm reserveLocals reserve_locals)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)


open Crypto.Secp256k1.PublicKey.ARM64 (emitCoordinate)
private def emitFlow (inp out : BitVec 12) : PublicFlow :=
  let code := emitCoordinate inp out
  [(code[0]!, [15, 20]), (code[1]!, [15, 20]), (code[2]!, [20]), (code[3]!, [15, 20])] ++
    fixedRegisters [15, 20] (code.drop 4)


private def storeFlow (y : Bool) : PublicFlow :=
  if y then emitFlow 128 32 else
    (emitFirst[0]!,[15,20]) :: fixedRegisters [15,20] (emitFirst.drop 1)

theorem store_public {base : BitVec 64} {s t u v : State} (same : SamePublic s t) (y : Bool)
    (x : Positioned base s u (atStore y)) (z : Positioned base t v (atStore y))
    (a : Stored base s u (store y u) y) (b : Stored base t v (store y v) y) :
    storeTrace y u = storeTrace y v := by
  have pc := x.pc.trans z.pc.symm
  have sp := x.stack.trans (same.local_eq.trans z.stack.symm)
  have dst := x.destination.trans (same.output.trans z.destination.symm)

  have pub : PublicRegisters [20] u v := by
    refine ⟨pc,sp,?_⟩
    intro r h
    simp only [List.mem_singleton] at h
    subst r
    exact dst
  exact flow_trace (storeFlow y) (code := storeCode y) (by cases y <;> decide +kernel)
    pub a.pos.live b.pos.live

theorem end_public {base : BitVec 64} {s t u v : State} (same : SamePublic s t)
    (x : Positioned base s u (pastStore true)) (z : Positioned base t v (pastStore true)) :
    endTrace u = endTrace v := by
  have pc := x.pc.trans z.pc.symm

  have pub : PublicRegisters [] u v :=
    ⟨pc,x.stack.trans (same.local_eq.trans z.stack.symm),by simp⟩
  exact flow_trace (fixedRegisters [] endCode) (code := endCode) (by decide +kernel)
    pub (done_effect _ x.live).live (done_effect _ z.live).live

theorem serialize_public {base : BitVec 64} {s t : State}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t)
    {u v : State} {p q} {x y : Nat × Nat}
    (first : LinkedExecution (imagesAt base) s p u) (second : LinkedExecution (imagesAt base) t q v)
    (r : Converted base s u x) (d : Converted base t v y) :
    serializeTrace u = serializeTrace v := by
  have l : Positioned base s u (atStore false) := ⟨r.pc,r.stack,r.destination,r.live⟩
  have m : Positioned base t v (atStore false) := ⟨d.pc,d.stack,d.destination,d.live⟩
  obtain ⟨a,b⟩ := left.write_path first false l
  obtain ⟨e,f⟩ := right.write_path second false m
  have g := (left.write_path (first.append a) true b.pos).2
  have h := (right.write_path (second.append e) true f.pos).2
  unfold serializeTrace
  rw [store_public same false l m b f,store_public same true b.pos f.pos g h,end_public same g.pos h.pos]

end Crypto.Secp256k1.Decompress.ARM64
