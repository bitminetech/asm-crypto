import Proofs.Secp256k1ECDH.X86EntryReplay
import Proofs.Secp256k1Verify.X86WriteCode
import Proofs.Secp256k1PointAffine.X86WrapperTrace

namespace Crypto.Secp256k1.Verify.X86_64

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
    simp [saveSlots, Crypto.HMACSHA256.X86_64.saveRegister, BitVec.add_assoc]
  have samePC := (pushed_pc s liveS).trans ((congrArg (fun p => p + 10#64) pc).trans (pushed_pc t liveT).symm)
  have shape : saveCode = pushes ++ [⟨.bin .sub .q (.reg .rsp) (.imm 840#64), 7⟩] := rfl
  rw [shape, trace_append, trace_append, pushes_trace, pushes_trace, pre]
  change _ ++ [((execute pushes s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 840#64), 7⟩ : Instr), [])] = _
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
  have samePC : (releaseFrame s 840#64 7).rip = (releaseFrame t 840#64 7).rip :=
    congrArg (fun p => p + BitVec.ofNat 64 7) pc
  have sameSP : (releaseFrame s 840#64 7).regs.get .rsp = (releaseFrame t 840#64 7).regs.get .rsp := by
    simp only [releaseFrame, Regs.get_set_same, sp]
  let add : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 840#64), 7⟩
  change parentTrace (add :: (returnSlots.map popInstruction ++ [returnInstr])) s =
    parentTrace (add :: (returnSlots.map popInstruction ++ [returnInstr])) t
  have operational (cpu : Cpu) (running : cpu.ms = none) : X86.step add cpu = releaseFrame cpu 840#64 7 :=
    release_step _ _ _ running
  have seen (cpu : Cpu) : observes cpu add = some [] := rfl
  simp only [parentTrace, operational s liveS, operational t liveT, seen, Option.getD_some, pc]
  rw [pops_trace, pops_trace, restore_observe returnSlots (s := releaseFrame s 840#64 7)
    (t := releaseFrame t 840#64 7) liveS liveT samePC sameSP (by decide +kernel)]


open ECDH.X86_64 (DataGrants data_grants_append observes parentTrace combine)
open Crypto.P256.PointLoad.X86_64 (copyInput copy_input)
open Crypto.Poly1305.X86_64 (dataEvents dataEvents_append push_observations CodeAuthority)
open SignImage.X86_64 (instructions)
open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (pushData popData readWord writeWord return_observations
  data_grants_of_events loadWord localAccesses execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots)
open Crypto.P256.PointLoad.X86_64 (permits_read)

set_option maxRecDepth 25000
set_option maxHeartbeats 3300000

theorem save_data (s : Cpu) (live : s.ms = none) :
    dataEvents saveCode s = some (pushData saveSlots (s.regs.get .rsp)) := by
  unfold saveCode Crypto.Poly1305.X86_64.callerEnter
  rw [dataEvents_append, push_observations _ _ live]
  rfl

theorem save_grants {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s) : DataGrants a saveCode s := by
  apply DataGrants.of_legacy (by decide +kernel)
  apply data_grants_of_events (save_data s c.live)
  intro access belongs p hit
  have addresses :
      pushData saveSlots (s.regs.get .rsp) =
        (List.range 6).map (fun n => ⟨true, (spills s).base + BitVec.ofNat 64 (8 * (5 - n)), 8⟩) := by
    rw [spills_base, show List.range 6 = [0,1,2,3,4,5] by decide +kernel]
    simp [pushData, saveSlots, writeWord, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [addresses] at belongs
  obtain ⟨n, bounded, rfl⟩ := List.mem_map.mp belongs
  obtain ⟨j, within, rfl⟩ := hit
  have index := List.mem_range.mp bounded
  change j < 8 at within
  have location : (spills s).base + BitVec.ofNat 64 (8 * (5 - n)) + BitVec.ofNat 64 j =
      (frame s).base + BitVec.ofNat 64 (840 + (8 * (5 - n) + j)) := by
    unfold spills Crypto.HMACSHA256.regionSlice
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  rw [location]
  exact c.stackWrite.grant _ (caller_region_contains_offset _ c.stackWrite.valid _ (by
    change 840 + (8 * (5 - n) + j) < 888
    omega))

theorem restore_grants {base : Val} {a : Authority} {s t : Cpu} (c : Initial base a s)
    (live : t.ms = none) (stack : t.regs.get .rsp = s.regs.get .rsp - 888#64) : DataGrants a restoreCode t := by
  apply DataGrants.of_legacy (by decide +kernel)
  have restoredAt : t.regs.get .rsp + 840#64 = (spills s).base := by rw [stack, spills_base]; bv_omega
  have events := return_observations t 840#64 7 live
  change Crypto.Poly1305.X86_64.dataEvents restoreCode t = _ at events
  rw [restoredAt] at events
  apply data_grants_of_events events
  intro access inside
  have addresses :
      popData returnSlots (spills s).base = (List.range 7).map
        (fun i => readWord ((spills s).base + BitVec.ofNat 64 (8 * i))) := by
    rw [show List.range 7 = [0,1,2,3,4,5,6] by decide +kernel]
    simp [popData, returnSlots, BitVec.add_assoc]
  rw [addresses] at inside
  obtain ⟨i, fit, rfl⟩ := List.mem_map.mp inside
  have bound := List.mem_range.mp fit
  by_cases ra : i = 6
  · subst i
    have addr : (spills s).base + BitVec.ofNat 64 (8 * 6) = (returnSlot s).base := by
      rw [spills_base]
      change s.regs.get .rsp - 48#64 + 48#64 = s.regs.get .rsp
      exact BitVec.sub_add_cancel _ _
    rw [addr]
    simpa only [readWord, BitVec.add_zero] using permits_read c.returnRead 0 8 (by change 8 ≤ 8; decide)
  · have fits : 840 + 8 * i + 8 ≤ (frame s).bytes := by change 840 + 8 * i + 8 ≤ 888; omega
    have addr : (spills s).base + BitVec.ofNat 64 (8 * i) =
        (frame s).base + BitVec.ofNat 64 (840 + 8 * i) := by
      unfold spills Crypto.HMACSHA256.regionSlice
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact permits_read c.stackRead _ 8 fits

end Crypto.Secp256k1.Verify.X86_64
