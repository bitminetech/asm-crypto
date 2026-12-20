import Proofs.P256Verify.X86DecodePair
import Proofs.P256Verify.X86PointKeep

namespace Crypto.P256.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 430000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ Coordinates m p r

structure Lifted (base : BitVec 64) (s t : Cpu) : Prop where
  pc : t.rip = base + 48#64
  stack : t.regs.get .rsp = localSP s
  digest : t.regs.get .r13 = s.regs.get .rsi
  signature : t.regs.get .r14 = s.regs.get .rdx
  output : t.regs.get .rbx = s.regs.get .rcx
  order : t.regs.get .r15 = base + 6672#64
  test : decodedValue (ECDH.basePoint (initialKey s)) (t.regs.get .rax) (byteView t.mem) (localSP s)
  live : t.ms = none

attribute [local irreducible] liftStart framed pointed initialKey decodedValue
variable {base a s events t}

theorem Decoded.result (h : Decoded base a s events t) : Lifted base s t := by
  have ret := h.finish
  have call := h.start.called
  have p := pointed_effect h.start.initial
  constructor
  · exact ret.pc.trans (call.link.trans (by rw [BitVec.add_assoc];rfl))
  · rw [ret.stack,h.start.sp,BitVec.sub_add_cancel]
  · exact (ret.restored 3).trans ((call.saved .r13 (by decide)).trans p.digest)
  · exact (ret.restored 4).trans ((call.saved .r14 (by decide)).trans p.signature)
  · exact (ret.restored 0).trans ((call.saved .rbx (by decide)).trans p.output)
  · exact (ret.restored 5).trans ((call.saved .r15 (by decide)).trans p.order)
  · have v := ret.value
    have key : ECDH.X86_64.initialKey (liftStart s) = initialKey s := h.start.key
    rw [key,h.start.output] at v
    simp only [slotAt,BitVec.add_zero] at v
    unfold decodedValue
    cases e : ECDH.basePoint (initialKey s) with
    | none => rw [e] at v;exact v
    | some q =>
      rw [e] at v
      have eq := v.2
      exact ⟨v.1,⟨congrArg PointAdd.Point.x eq,congrArg PointAdd.Point.y eq,congrArg PointAdd.Point.z eq⟩⟩
  · exact ret.live

theorem Decoded.update (h : Decoded base a s events t) :
    BufferUpdate (byteView (framed s).mem) (byteView t.mem) (localSP s) 920 0 96 := by
  have ret := h.finish
  have c := h.start
  have frameAt : PointLoad.X86_64.stackAt (liftStart s) = substack (localSP s) 8 240 := by
    rw [PointLoad.X86_64.stackAt,c.sp]; rfl
  apply BufferUpdate.child c.space (by decide) (link := 8) (bytes := 240) (by decide)
  intro p stack output back
  have same : (byteView t.mem).cells p = (byteView (liftStart s).mem).cells p := by
    simp only [byteView,Arm64.Memory.ofFn]
    rw [ret.frame p]
    change ¬ ((PointLoad.X86_64.outputAt (liftStart s)).Contains p ∨ (PointLoad.X86_64.stackAt (liftStart s)).Contains p)
    rw [frameAt,c.output]
    exact not_or_intro output stack
  rw [same,c.called.memory,(pointed_effect c.initial).memory,byteView_write64,(pointed_effect c.initial).stack]
  apply Crypto.ARM64.Imported.write64_cells_outside
  have fit := (c.space.stack 0 8 (by decide)).1
  rw [Space.link_slot] at fit back
  exact Crypto.ARM64.Imported.caller_outside_delta _ fit p back

end Crypto.P256.Verify.X86_64
