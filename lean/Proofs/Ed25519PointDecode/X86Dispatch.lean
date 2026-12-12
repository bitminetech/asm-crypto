import Proofs.Ed25519PointDecode.X86Children

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte ObservedByte)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess blockObservation)

def FieldStage.enter (f : FieldStage) (s : Cpu) : Cpu := step f.callInstruction (run f.arguments s)

def FieldStage.argument (f : FieldStage) (dest : GPR) : Argument :=
  match f.args.find? (fun arg => arg.destination == dest) with
  | some arg => arg.argument
  | none => .register dest

def dispatchLink (s : Cpu) : Region := ⟨s.regs.get .rsp - 8#64, 8⟩

def FieldStage.observations (f : FieldStage) (s : Cpu) : List Event :=
  let ready := run f.arguments s
  blockObservation f.arguments s ++ [(ready.rip, f.callInstruction, seedCallAccess ready)]

theorem dispatchObservations_paired {base : Val} {s t : Cpu} (i : Fin fieldStages.size)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (pcS : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
    (pcT : t.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    (stageAt i).observations s = (stageAt i).observations t := by
  have a := fieldStage_arguments_effect i base s liveS pcS
  have b := fieldStage_arguments_effect i base t liveT pcT
  dsimp only [FieldStage.observations]
  rw [fieldStage_arguments_paired i liveS liveT pcS pcT, a.rip, b.rip, seedCallAccess, seedCallAccess,
    a.stack, b.stack, stack]

structure DispatchResult (base : Val) (auth : Authority) (s : Cpu)
    (i : Fin fieldStages.size) (events : List Event) : Prop where
  path : NativePath base auth s events ((stageAt i).enter s)
  observations : events = (stageAt i).observations s
  bound : events.length ≤ 8
  live : ((stageAt i).enter s).ms = none
  pc : ((stageAt i).enter s).rip = (stageAt i).target base
  link : ((stageAt i).enter s).mem.readSize .q (((stageAt i).enter s).regs.get .rsp) =
    (stageAt i).resume base
  stack : ((stageAt i).enter s).regs.get .rsp = s.regs.get .rsp - 8#64
  registers : ∀ r, r ≠ .rsp → ((stageAt i).enter s).regs.get r =
    ((stageAt i).argument r).address base s
  keeps : ∀ p, ¬(dispatchLink s).Contains p → ((stageAt i).enter s).mem.read p = s.mem.read p

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5600000 in
private theorem readyRegisters {base : Val} {s : Cpu} (i : Fin fieldStages.size)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC) (r : GPR) :
    (run (stageAt i).arguments s).regs.get r = ((stageAt i).argument r).address base s := by
  unfold FieldStage.arguments
  rw [arguments_fold, List.nil_append, runArgumentInstructions_effect base _ _ _ live pc]
  fin_cases i <;> cases r <;>
    simp (config := {decide := true}) [stageAt, fieldStages, FieldStage.argument, runArgumentInstructions,
      Argument.address, Regs.get_set_same, Regs.get_set_ne]

theorem dispatch {base : Val} {s : Cpu} {auth : Authority} (i : Fin fieldStages.size)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
    (text : loaded instructions base s) (rights : CodeAuthority instructions base auth)
    (target : canonical ((stageAt i).target base) = true)
    (extent : (dispatchLink s).Valid)
    (stack : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ auth.writable p) :
    ∃ events, DispatchResult base auth s i events := by
  let f := stageAt i
  let ready := run f.arguments s
  have args := fieldStage_arguments_effect i base s live pc
  obtain ⟨events, preparation, length, observed⟩ := NativePath.ofSeedAccess (fieldStage_prepare i live pc text rights)
  obtain ⟨call, hit, link, sp⟩ := fieldStage_call i live pc text rights target stack
  have direct := NativePath.ofDirect args.live call
  refine ⟨_, ⟨preparation.append direct, ?_, ?_, call.live, hit, link, sp, ?_, ?_⟩⟩
  · unfold FieldStage.observations
    rw [observed]
    rfl
  · rw [List.length_append, length]
    change (stageAt i).arguments.length + 1 ≤ 8
    fin_cases i <;> decide +kernel
  · intro r other
    have canon : canonical (ready.rip + 5#64 + f.displacement) = true := by rw [← call.pc]; exact hit.symm ▸ target
    have native := Crypto.HMACSHA256.X86_64.direct_call ready f.displacement args.live canon
    change (step (seedCall f.displacement) ready).regs.get r = _
    rw [show step (seedCall f.displacement) ready = _ from native]
    change (ready.regs.set .rsp (ready.regs.get .rsp - 8#64)).get r = _
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm other)]
    exact readyRegisters i live pc r
  · intro p apart
    have noAccess (seen : ObservedByte (seedCallAccess ready) true p) : False := by
      obtain ⟨a, present, _, offset, fit, addr⟩ := seen
      rw [seedCallAccess, List.mem_singleton] at present
      subst a
      apply apart
      have r := args.stack
      change p = ready.regs.get .rsp - 8#64 + BitVec.ofNat 64 offset at addr
      rw [r] at addr
      rw [addr]
      exact Crypto.ARM64.Imported.caller_region_contains_offset _ extent offset fit
    exact (direct.keeps p (by intro e member; simp only [List.mem_singleton] at member; subst e; exact noAccess)).trans
      (congrArg (fun mem : Mem => mem.read p) args.memory)

end Crypto.Ed25519.PointDecode.X86_64
