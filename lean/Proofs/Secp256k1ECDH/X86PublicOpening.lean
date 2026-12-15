import Proofs.Secp256k1ECDH.X86PublicInput
import Proofs.Secp256k1PointAffine.X86WrapperTrace

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Secp256k1.PointMul.X86_64 (saveCode)
open Crypto.Kzg.FrMul.X86_64 (push_observe observe)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

private theorem pushes_trace (slots : List (GPR × Nat)) (s : Cpu) :
    parentTrace (slots.map fun (reg, width) => ⟨.push .q (.reg reg), width⟩) s =
      observe (slots.map fun (reg, width) => ⟨.push .q (.reg reg), width⟩) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨reg, len⟩ := slot
    simp only [List.map_cons, parentTrace, observe, ih]
    rfl

theorem save_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace saveCode s = parentTrace saveCode t := by
  let pushes := saveSlots.map fun (r, n) => (⟨.push .q (.reg r), n⟩ : Instr)
  have pre : observe pushes s = observe pushes t := push_observe saveSlots liveS liveT pc sp
  have pushed_pc (q : Cpu) (live : q.ms = none) : (execute pushes q).rip = q.rip + 10#64 := by
    change (X86.run pushes q).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers _ _ live]
    simp [pushes, saveSlots, Crypto.HMACSHA256.X86_64.saveRegister, BitVec.add_assoc]
  have samePC := (pushed_pc s liveS).trans ((congrArg (fun p => p + 10#64) pc).trans (pushed_pc t liveT).symm)
  have shape : saveCode = pushes ++ [⟨.bin .sub .q (.reg .rsp) (.imm 296#64), 7⟩] := rfl
  rw [shape, trace_append, trace_append, pushes_trace, pushes_trace, pre]
  change _ ++ [((execute pushes s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 296#64), 7⟩ : Instr), [])] = _
  rw [samePC]
  rfl


theorem pointers_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace pointerCode s = parentTrace pointerCode t := by
  simp only [pointerCode,parentTrace,Crypto.Secp256k1.PointAffine.X86_64.move_state,
    Crypto.Secp256k1.PointAffine.X86_64.withArgument,liveS,liveT,pc]
  rfl

theorem start_public {base : Val} {a b : Crypto.Baseline.Authority} {s t : Cpu}
    (c : Initial base a s) (d : Initial base b t) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    startEvents s = startEvents t := by
  have fs := framed_effect s c.live
  have ft := framed_effect t d.live
  have pc := c.pc.trans d.pc.symm
  have fpc : (framed s).rip = (framed t).rip := by rw [fs.pc, ft.pc, pc]
  have left := load_args c
  have right := load_args d
  unfold startEvents openingCode
  rw [trace_append,trace_append,save_public pc sp c.live d.live,← show framed s = execute saveCode s from rfl,← show framed t = execute saveCode t from rfl,
    pointers_public fpc fs.live ft.live,left.pc,right.pc,left.stack,right.stack,sp]

theorem peer_gate_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace peerGate s = parentTrace peerGate t := by
  simp only [peerGate,parentTrace,peer_test s liveS,peer_test t liveT,peerTested,pc]
  rfl

end Crypto.Secp256k1.ECDH.X86_64
