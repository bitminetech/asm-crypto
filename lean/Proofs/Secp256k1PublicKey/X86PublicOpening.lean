import Proofs.Secp256k1PublicKey.X86PublicInput
import Proofs.Secp256k1PointAffine.X86WrapperTrace

namespace Crypto.Secp256k1.PublicKey.X86_64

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

theorem pointers_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace pointerCode s = parentTrace pointerCode t := by
  simp [pointerCode, parentTrace, observes, Crypto.P256.PointLoad.X86_64.moveArgument,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Crypto.Poly1305.X86_64.move_effect, liveS, liveT, pc]
  change (step (Crypto.Poly1305.X86_64.move .rbx .rdi) s).rip =
    (step (Crypto.Poly1305.X86_64.move .rbx .rdi) t).rip
  rw [Crypto.Poly1305.X86_64.move_effect s .rbx .rdi liveS,
    Crypto.Poly1305.X86_64.move_effect t .rbx .rdi liveT, pc]

theorem opening_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace openingCode s = parentTrace openingCode t := by
  have fs := framed_effect s liveS
  have ft := framed_effect t liveT
  have fpc : (framed s).rip = (framed t).rip := by rw [fs.pc, ft.pc, pc]
  have pmS := pointer_effect (framed s) fs.live
  have pmT := pointer_effect (framed t) ft.live
  have ppc : (pointed s).rip = (pointed t).rip := by
    change (execute pointerCode (framed s)).rip = (execute pointerCode (framed t)).rip
    rw [pmS.pc, pmT.pc, fpc]
  have pin : (pointed s).regs.get .rbx = (pointed t).regs.get .rbx := by
    change (execute pointerCode (framed s)).regs.get .rbx = (execute pointerCode (framed t)).regs.get .rbx
    rw [pmS.input, pmT.input, fs.regs, ft.regs]
    simpa [Regs.get_set_ne] using input
  simp only [openingCode, trace_append, Crypto.Poly1305.X86_64.execute_append]
  change parentTrace saveCode s ++ parentTrace pointerCode (framed s) ++ parentTrace loadKey (pointed s) =
    parentTrace saveCode t ++ parentTrace pointerCode (framed t) ++ parentTrace loadKey (pointed t)
  rw [save_public pc sp liveS liveT, pointers_public fpc fs.live ft.live,
    load_key_public ppc pin pmS.live pmT.live]

end Crypto.Secp256k1.PublicKey.X86_64
