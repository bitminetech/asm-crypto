import Proofs.Secp256k1Verify.X86DecodePair
import Proofs.Secp256k1Verify.X86PointKeep

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 430000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Decompress (PointView point_view)

def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ PointView m p r

attribute [local irreducible] LiftX.lift LiftX.X86_64.inputBytes LiftX.pointBytes PointAdd.encode

private theorem decode_result (v : Cpu) (code : BitVec 64) (m : Arm64.Memory)
    (val : LiftX.X86_64.agrees v code m) :
    decodedValue (LiftX.lift (LiftX.X86_64.inputBytes v)) code m (LiftX.X86_64.outputBuffer v).base := by
  have bridge (q : Option PointMul.Point)
      (eq : LiftX.reference (LiftX.X86_64.inputBytes v) = q.map PointAdd.encode) :
      decodedValue q code m (LiftX.X86_64.outputBuffer v).base := by
    unfold LiftX.X86_64.agrees at val
    rw [eq] at val
    cases q with
    | none => exact val
    | some r =>
      change code = 0#64 ∧ LiftX.pointBytes m (LiftX.X86_64.outputBuffer v).base = PointAdd.encode r at val
      exact And.intro val.1 (point_view val.2)
  exact bridge (LiftX.lift _) rfl


structure Lifted (base : BitVec 64) (s t : Cpu) : Prop where
  pc : t.rip = base + 48#64
  stack : t.regs.get .rsp = localSP s
  digest : t.regs.get .r13 = s.regs.get .rsi
  signature : t.regs.get .r14 = s.regs.get .rdx
  output : t.regs.get .rbx = s.regs.get .rcx
  order : t.regs.get .r15 = base + 6192#64
  test : decodedValue (LiftX.lift (initialKey s)) (t.regs.get .rax) (byteView t.mem) (localSP s)
  live : t.ms = none

attribute [local irreducible] liftStart framed pointed initialKey decodedValue
variable {base a s events t}

theorem Decoded.result (h : Decoded base a s events t) : Lifted base s t := by
  obtain ⟨u,res,ret⟩ := h.finish
  have call := h.start.called
  have p := pointed_effect h.start.initial
  constructor
  · exact ret.pc.trans (call.link.trans (by rw [BitVec.add_assoc];rfl))
  · rw [ret.stack,h.start.sp,BitVec.sub_add_cancel]
  · exact (ret.restored 3).trans ((call.saved .r13 (by decide)).trans p.digest)
  · exact (ret.restored 4).trans ((call.saved .r14 (by decide)).trans p.signature)
  · exact (ret.restored 0).trans ((call.saved .rbx (by decide)).trans p.output)
  · exact (ret.restored 5).trans ((call.saved .r15 (by decide)).trans p.order)
  · have v := decode_result _ _ _ res.value
    rw [h.start.key,h.start.output] at v
    simp only [slotAt,BitVec.add_zero] at v
    rw [ret.status,ret.memory]
    exact v
  · exact ret.live

theorem Decoded.update (h : Decoded base a s events t) :
    BufferUpdate (byteView (framed s).mem) (byteView t.mem) (localSP s) 920 0 96 := by
  obtain ⟨u,res,ret⟩ := h.finish
  have c := h.start
  have frameAt : LiftX.X86_64.stackBuffer (liftStart s) = substack (localSP s) 8 464 := by
    rw [LiftX.X86_64.stackBuffer,c.sp]; rfl
  apply BufferUpdate.child c.space (by decide) (link := 8) (bytes := 464) (by decide)
  intro p stack output back
  have same : (byteView t.mem).cells p = (byteView (liftStart s).mem).cells p := by
    rw [ret.memory]
    apply res.frame.unchanged
    · change ¬ (LiftX.X86_64.stackBuffer (liftStart s)).Contains p
      rw [frameAt]; exact stack
    · change ¬ (LiftX.X86_64.outputBuffer (liftStart s)).Contains p
      rw [c.output]; exact output
  rw [same,c.called.memory,(pointed_effect c.initial).memory,byteView_write64,(pointed_effect c.initial).stack]
  apply Crypto.ARM64.Imported.write64_cells_outside
  have fit := (c.space.stack 0 8 (by decide)).1
  rw [Space.link_slot] at fit back
  exact Crypto.ARM64.Imported.caller_outside_delta _ fit p back

end Crypto.Secp256k1.Verify.X86_64
