import Proofs.Secp256k1Sign.X86Rejected
import Proofs.Secp256k1PointAffine.X86WrapperTrace

namespace Crypto.Secp256k1.Sign.X86_64

open X86
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction releaseFrame release_step)
open Crypto.Kzg.FrMul.X86_64 (push_observe restore_observe observe)
open ECDH.X86_64 (parentTrace trace_append observes)
open Crypto.P256.PointLoad.X86_64 (moveArgument)

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000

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
  have shape : saveCode = pushes ++ [⟨.bin .sub .q (.reg .rsp) (.imm 1016#64), 7⟩] := rfl
  rw [shape, trace_append, trace_append, pushes_trace, pushes_trace, pre]
  change _ ++ [((execute pushes s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 1016#64), 7⟩ : Instr), [])] = _
  rw [samePC]
  rfl


private theorem pops_trace (slots : List (GPR × Nat)) (s : Cpu) :
    parentTrace (slots.map popInstruction ++ [returnInstr]) s =
      observe (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨reg, len⟩ := slot
    simp only [List.map_cons, List.cons_append, parentTrace, observe, ih]
    rfl

theorem restore_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace restoreCode s = parentTrace restoreCode t := by
  have samePC : (releaseFrame s 1016#64 7).rip = (releaseFrame t 1016#64 7).rip :=
    congrArg (fun p => p + BitVec.ofNat 64 7) pc
  have sameSP : (releaseFrame s 1016#64 7).regs.get .rsp = (releaseFrame t 1016#64 7).regs.get .rsp := by
    simp only [releaseFrame, Regs.get_set_same, sp]
  let add : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 1016#64), 7⟩
  change parentTrace (add :: (returnSlots.map popInstruction ++ [returnInstr])) s =
    parentTrace (add :: (returnSlots.map popInstruction ++ [returnInstr])) t
  have operational (cpu : Cpu) (running : cpu.ms = none) : X86.step add cpu = releaseFrame cpu 1016#64 7 :=
    release_step _ _ _ running
  have seen (cpu : Cpu) : observes cpu add = some [] := rfl
  simp only [parentTrace, operational s liveS, operational t liveT, seen, Option.getD_some, pc]
  rw [pops_trace, pops_trace, restore_observe returnSlots (s := releaseFrame s 1016#64 7)
    (t := releaseFrame t 1016#64 7) liveS liveT samePC sameSP (by decide +kernel)]


theorem pointers_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace pointers s = parentTrace pointers t := by
  simp [pointers, parentTrace, observes, moveArgument, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    X86.step, Cpu.stopped, liveS, liveT, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, pc]

attribute [local irreducible] execute parentTrace

theorem key_trace {s t : Cpu} (pc : s.rip = t.rip) (key : s.regs.get .r12 = t.regs.get .r12)
    (base : s.regs.get .r15 = t.regs.get .r15) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace (loadInput .key ++ gate) s = parentTrace (loadInput .key ++ gate) t := by
  have a := read_input .key s ls
  have b := read_input .key t lt
  have table : (execute (loadInput .key) s).regs.get .r15 =
      (execute (loadInput .key) t).regs.get .r15 := by
    rw [a.saved _ (by decide) (by decide) (by decide) (by decide),
      b.saved _ (by decide) (by decide) (by decide) (by decide), base]
  have next : (execute (loadInput .key) s).rip = (execute (loadInput .key) t).rip := by rw [a.pc,b.pc,pc]
  rw [trace_append, trace_append, input_public .key pc key ls lt, gate_public next table a.live b.live]

theorem prefix_public {base : Val} {a b : Authority} {s t : Cpu} (c : Initial base a s) (d : Initial base b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (key : s.regs.get .rdi = t.regs.get .rdi) :
    parentTrace prefixCode s = parentTrace prefixCode t := by
  have fs := framed_effect s c.live
  have ft := framed_effect t d.live
  have pc := c.pc.trans d.pc.symm
  have fp : (framed s).rip = (framed t).rip := by rw [fs.pc,ft.pc,pc]
  have ps := pointed_effect c
  have pt := pointed_effect d
  have front := pointers_public fp fs.live ft.live
  have back := key_trace (ps.pc.trans pt.pc.symm) (ps.key.trans (key.trans pt.key.symm))
    (ps.table.trans pt.table.symm) ps.live pt.live
  unfold pointed framed at back
  unfold framed at front
  rw [prefixCode, List.append_assoc (saveCode ++ pointers), trace_append _ _ s, trace_append _ _ t,
    execute_append, execute_append, back, trace_append saveCode pointers s, trace_append saveCode pointers t, save_public pc sp c.live d.live, front]

theorem rejected_pair {base : Val} {a b : Authority} {s t : Cpu} (c : Initial base a s) (d : Initial base b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (key : s.regs.get .rdi = t.regs.get .rdi)
    (badS : valid (inputValue s) = false) (badT : valid (inputValue t) = false) :
    parentTrace prefixCode s ++ parentTrace restoreCode (tested s) =
      parentTrace prefixCode t ++ parentTrace restoreCode (tested t) ∧
    Rejected s (rejected s) ∧ Rejected t (rejected t) := by
  obtain ⟨ps,rs⟩ := rejected_returns c badS
  obtain ⟨pt,rt⟩ := rejected_returns d badT
  have gs := decision c
  have gt := decision d
  have stack : (tested s).regs.get .rsp = (tested t).regs.get .rsp := by rw [gs.stack,gt.stack,sp]
  exact ⟨congrArg₂ List.append (prefix_public c d sp key)
    (restore_public (ps.trans pt.symm) stack gs.live gt.live), rs, rt⟩

end Crypto.Secp256k1.Sign.X86_64
