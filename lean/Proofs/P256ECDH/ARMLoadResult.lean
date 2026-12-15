import Proofs.P256ECDH.ARMReturning
import Proofs.P256ECDH.ARMEntry
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.P256.ECDH.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.P256.PointLoad (bytesAt)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad.ARM64 (initialKey outputPoint inputAt outputAt borrowScope
  Resources clipped OrdinaryReturn imageAt Restored readLimbs_view)
open Crypto.BlsFp12Mul.ARM64 (view view_mem restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE toLE_inj)

set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

private theorem split_bytes {n m : Nat} {a c : Vector UInt8 n} {b d : Vector UInt8 m}
    (h : a ++ b = c ++ d) : a = c ∧ b = d := by
  have eq := congrArg Vector.toList h
  rw [Vector.toList_append,Vector.toList_append] at eq
  obtain ⟨ac,bd⟩ := List.append_inj eq (by simp)
  exact ⟨Vector.toList_inj.mp ac, Vector.toList_inj.mp bd⟩

theorem coordinates_of_encoding (s : State) (p : BitVec 64) (q : PointMul.Point)
    (bytes : outputPoint s p = PointMul.encode q) :
    PointAdd.ARM64.readPoint s p = PointAdd.ARM64.residues q := by
  unfold outputPoint PointMul.encode PointAdd.encode at bytes
  dsimp only at bytes
  obtain ⟨ab,z⟩ := split_bytes bytes
  obtain ⟨x,y⟩ := split_bytes ab
  have eq (w : Crypto.P256.ModAdd.Words) (v : EthLib.Cryptography.Secp256r1.Montgomery)
      (same : toLE 32 w.value = toLE 32 v.raw.val) : w.value = v.raw.val :=
    toLE_inj w.value_lt (Nat.lt_trans v.lt (by decide +kernel)) same
  unfold PointAdd.ARM64.readPoint PointAdd.ARM64.residues
  rw [eq (readLimbs s.mem p) q.x x, eq (readLimbs s.mem (p + 32#64)) q.y y,
    eq (readLimbs s.mem (p + 64#64)) q.z z]

theorem clipped_key {base : BitVec 64} (c : Resources base) :
    initialKey (clipped c).cpu = initialKey c.cpu := by
  change bytesAt (view (borrowScope base c.cpu) c.cpu).mem (inputAt c.cpu).base = _
  simp only [initialKey, bytesAt, AES128GHASH.RV64.octets, view_mem, restricted_read8]

structure LoadedPeer (base : BitVec 64) (cpu out : State) : Prop where
  restored : Restored cpu out
  live : out.status = .Running
  frame : ∀ p, ¬(borrowScope base cpu).exclusive p → out.mem.cells p = cpu.mem.cells p
  value : match basePoint (initialKey cpu) with
    | none => out.readReg64 .x0 = 5#64
    | some q => out.readReg64 .x0 = 0#64 ∧
        PointAdd.ARM64.readPoint out (outputAt cpu).base = PointAdd.ARM64.residues q

theorem restore_peer {base : BitVec 64} (c : Resources (loadBase base)) {out : State}
    {events : List InstructionObservation}
    (native : LinkedExecution (imageAt (loadBase base)) (clipped c).cpu events out)
    (result : OrdinaryReturn (clipped c) out) :
    ∃ final, LinkedExecution (imagesAt base) c.cpu events final ∧ LoadedPeer (loadBase base) c.cpu final := by
  obtain ⟨final, path, restored, frame⟩ :=
    restore_linked_path (scope := borrowScope (loadBase base) c.cpu) native c.cpu rfl
  subst out
  refine ⟨final,embed_load path,⟨⟨result.restored.pc,result.restored.stack,result.restored.registers⟩,
    result.running,frame,?_⟩⟩
  have value := result.result
  rw [clipped_key,load_eq] at value
  cases h : basePoint (initialKey c.cpu) with
  | none => rw [h] at value; exact value
  | some q =>
    rw [h] at value
    simp only [Option.map_some] at value
    refine ⟨value.1,coordinates_of_encoding _ _ _ ?_⟩
    have bytes := value.2
    change outputPoint (view _ final) (outputAt c.cpu).base = _ at bytes
    simpa only [outputPoint,readLimbs_view] using bytes

end Crypto.P256.ECDH.ARM64
