import Proofs.Ed25519PointDecode.X86Code
import Proofs.Ed25519PublicKey.X86FragmentFromText

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess SeedCallPlacement MachineSeedCallView
  MachineSeedAccess machineSeedCall_replays blockObservation)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment observedDataGrants fragmentPlacement_fromText)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded decodeAt)

inductive FieldOperation where
  | mul | add | sub | pow | freeze
  deriving DecidableEq

def FieldOperation.offset : FieldOperation → Nat
  | .mul => mulOffset
  | .add => addOffset
  | .sub => subOffset
  | .pow => powOffset
  | .freeze => freezeOffset

inductive Argument where
  | register (source : GPR)
  | pointer (source : GPR) (offset : Nat)
  | literal (offset : Nat)

structure ArgumentInstruction where
  destination : GPR
  argument : Argument
  width : Nat

def ArgumentInstruction.code (a : ArgumentInstruction) (pc : Nat) : Instr :=
  let d := a.destination
  match a.argument with
  | .register r => ⟨.mov .q (.reg d) (.reg r), a.width⟩
  | .pointer r n => ⟨.lea .q d {base := some r, disp := BitVec.ofNat 64 n}, a.width⟩
  | .literal n => ⟨.lea .q d {ripRel := true, disp := BitVec.ofNat 64 n - BitVec.ofNat 64 (pc + a.width)}, a.width⟩

structure FieldStage where
  first : Nat
  startPC : Nat
  callPC : Nat
  operation : FieldOperation
  args : List ArgumentInstruction

def FieldStage.arguments (s : FieldStage) : List Instr :=
  (s.args.foldl (fun (code, pc) arg =>
    (code ++ [arg.code pc], pc + arg.width)) ([], s.startPC)).1

def FieldStage.displacement (s : FieldStage) : Val :=
  BitVec.ofNat 64 s.operation.offset - BitVec.ofNat 64 (s.callPC + 5)

def FieldStage.callInstruction (s : FieldStage) : Instr := seedCall s.displacement

def FieldStage.target (s : FieldStage) (base : Val) : Val :=
  base + BitVec.ofNat 64 s.operation.offset

def FieldStage.resume (s : FieldStage) (base : Val) : Val :=
  base + BitVec.ofNat 64 (s.callPC + 5)

def fieldStages : Array FieldStage := #[
  ⟨36, 192, 205, .mul, [⟨.rdi, .pointer .rsp 0, 4⟩, ⟨.rsi, .pointer .rsp 0, 4⟩, ⟨.rdx, .pointer .rsp 32, 5⟩]⟩,
  ⟨40, 210, 227, .mul, [⟨.rdx, .pointer .rsp 96, 5⟩, ⟨.rdi, .pointer .rsp 32, 5⟩, ⟨.rsi, .literal coefficientOffset, 7⟩]⟩,
  ⟨44, 232, 250, .add, [⟨.rdi, .pointer .rsp 96, 5⟩, ⟨.rsi, .pointer .rsp 320, 8⟩, ⟨.rdx, .pointer .rsp 64, 5⟩]⟩,
  ⟨48, 255, 273, .sub, [⟨.rdi, .pointer .rsp 32, 5⟩, ⟨.rsi, .pointer .rsp 320, 8⟩, ⟨.rdx, .pointer .rsp 96, 5⟩]⟩,
  ⟨52, 278, 293, .mul, [⟨.rdi, .pointer .rsp 64, 5⟩, ⟨.rsi, .pointer .rsp 64, 5⟩, ⟨.rdx, .pointer .rsp 32, 5⟩]⟩,
  ⟨56, 298, 316, .mul, [⟨.rdi, .pointer .rsp 32, 5⟩, ⟨.rsi, .pointer .rsp 64, 5⟩, ⟨.rdx, .pointer .rsp 128, 8⟩]⟩,
  ⟨60, 321, 342, .mul, [⟨.rdi, .pointer .rsp 128, 8⟩, ⟨.rsi, .pointer .rsp 128, 8⟩, ⟨.rdx, .pointer .rsp 32, 5⟩]⟩,
  ⟨64, 347, 365, .mul, [⟨.rdi, .pointer .rsp 32, 5⟩, ⟨.rsi, .pointer .rsp 64, 5⟩, ⟨.rdx, .pointer .rsp 256, 8⟩]⟩,
  ⟨68, 370, 391, .mul, [⟨.rdi, .pointer .rsp 96, 5⟩, ⟨.rsi, .pointer .rsp 256, 8⟩, ⟨.rdx, .pointer .rsp 192, 8⟩]⟩,
  ⟨72, 396, 419, .pow, [⟨.rdi, .pointer .rsp 192, 8⟩, ⟨.rsi, .literal exponentOffset, 7⟩, ⟨.rdx, .pointer .rsp 256, 8⟩]⟩,
  ⟨76, 424, 445, .mul, [⟨.rdi, .pointer .rsp 96, 5⟩, ⟨.rsi, .pointer .rsp 128, 8⟩, ⟨.rdx, .pointer .rsp 160, 8⟩]⟩,
  ⟨80, 450, 471, .mul, [⟨.rdi, .pointer .rsp 160, 8⟩, ⟨.rsi, .pointer .rsp 256, 8⟩, ⟨.rdx, .pointer .rsp 32, 5⟩]⟩,
  ⟨84, 476, 494, .mul, [⟨.rdi, .pointer .rsp 32, 5⟩, ⟨.rsi, .pointer .rsp 32, 5⟩, ⟨.rdx, .pointer .rsp 224, 8⟩]⟩,
  ⟨88, 499, 520, .mul, [⟨.rdi, .pointer .rsp 224, 8⟩, ⟨.rsi, .pointer .rsp 64, 5⟩, ⟨.rdx, .pointer .rsp 256, 8⟩]⟩,
  ⟨92, 525, 541, .freeze, [⟨.rdi, .pointer .rsp 256, 8⟩, ⟨.rsi, .pointer .rsp 224, 8⟩]⟩,
  ⟨95, 546, 559, .freeze, [⟨.rdi, .pointer .rsp 96, 5⟩, ⟨.rsi, .pointer .rsp 128, 8⟩]⟩,
  ⟨98, 564, 588, .sub, [⟨.rdi, .pointer .rsp 288, 8⟩, ⟨.rsi, .pointer .rsp 128, 8⟩, ⟨.rdx, .pointer .rsp 256, 8⟩]⟩,
  ⟨102, 593, 609, .freeze, [⟨.rdi, .pointer .rsp 256, 8⟩, ⟨.rsi, .pointer .rsp 192, 8⟩]⟩,
  ⟨130, 773, 793, .mul, [⟨.rdx, .pointer .rsp 160, 8⟩, ⟨.rdi, .pointer .rsp 32, 5⟩, ⟨.rsi, .literal sqrtMinusOneOffset, 7⟩]⟩,
  ⟨135, 806, 814, .freeze, [⟨.rdi, .register .r12, 3⟩, ⟨.rsi, .pointer .rsp 96, 5⟩]⟩,
  ⟨149, 863, 884, .sub, [⟨.rdi, .pointer .rsp 288, 8⟩, ⟨.rsi, .pointer .rsp 96, 5⟩, ⟨.rdx, .pointer .rsp 160, 8⟩]⟩,
  ⟨153, 889, 902, .freeze, [⟨.rdi, .pointer .rsp 160, 8⟩, ⟨.rsi, .pointer .rsp 96, 5⟩]⟩,
  ⟨176, 1009, 1022, .mul, [⟨.rdx, .pointer .rbx 96, 4⟩, ⟨.rdi, .pointer .rsp 96, 5⟩, ⟨.rsi, .pointer .rsp 0, 4⟩]⟩]

def stageAt (i : Fin fieldStages.size) : FieldStage := fieldStages[i]

set_option maxRecDepth 16000 in
theorem fieldStages_decoded :
    ∀ i : Fin fieldStages.size,
      let field := stageAt i
      byteLength (instructions.take field.first) = field.startPC ∧
      byteLength (instructions.take (field.first + field.args.length)) = field.callPC ∧
      ((instructions.drop field.first).take (field.args.length + 1)).mapM decode =
        some (field.arguments ++ [field.callInstruction]) := by
  decide +kernel

def Argument.address (base : Val) (s : Cpu) : Argument → Val
  | .register r => s.regs.get r
  | .pointer r n => s.regs.get r + BitVec.ofNat 64 n
  | .literal n => base + BitVec.ofNat 64 n

private theorem stepArgument (a : ArgumentInstruction) (base : Val) (pc : Nat) (s : Cpu)
    (live : s.ms = none) (atPC : s.rip = base + BitVec.ofNat 64 pc) :
    step (a.code pc) s =
      {s with
        regs := s.regs.set a.destination (a.argument.address base s)
        rip := base + BitVec.ofNat 64 (pc + a.width)} := by
  obtain ⟨d, arg, n⟩ := a
  cases arg with
  | register r =>
    simp [ArgumentInstruction.code, Argument.address, step_mov_reg_reg, Live, live,
      Cpu.getReg, atPC, BitVec.ofNat_add, BitVec.add_assoc]
  | pointer r offset =>
    simp [ArgumentInstruction.code, Argument.address, step, Cpu.stopped, live,
      Op.lockIllegal, Ea.offset, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, atPC, BitVec.ofNat_add, BitVec.add_assoc]
  | literal offset =>
    simp [ArgumentInstruction.code, Argument.address, step, Cpu.stopped, live,
      Op.lockIllegal, Ea.offset, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, atPC, BitVec.ofNat_add, BitVec.add_assoc]
    congr 1
    bv_omega

def runArgumentInstructions (base : Val) (pc : Nat) (s : Cpu) :
    List ArgumentInstruction → Cpu
  | [] => s
  | a :: tail =>
      runArgumentInstructions base (pc + a.width)
        {s with
          regs := s.regs.set a.destination (a.argument.address base s)
          rip := base + BitVec.ofNat 64 (pc + a.width)} tail

def argumentInstructions (pc : Nat) : List ArgumentInstruction → List Instr
  | [] => []
  | a :: tail => a.code pc :: argumentInstructions (pc + a.width) tail

theorem runArgumentInstructions_effect (base : Val) (pc : Nat) (s : Cpu)
    (args : List ArgumentInstruction) (live : s.ms = none) (atPC : s.rip = base + BitVec.ofNat 64 pc) :
    run (argumentInstructions pc args) s = runArgumentInstructions base pc s args := by
  induction args generalizing s pc with
  | nil => rfl
  | cons a tail ih =>
    change run (argumentInstructions (pc + a.width) tail) (step (a.code pc) s) = _
    rw [stepArgument _ _ _ _ live atPC]
    exact ih _ _ live rfl

private def argumentEvents (base : Val) (pc : Nat) : List ArgumentInstruction → List Event
  | [] => []
  | a :: tail => (base + BitVec.ofNat 64 pc, a.code pc, []) :: argumentEvents base (pc + a.width) tail

private theorem argumentEvents_observed (base : Val) (pc : Nat) (s : Cpu)
    (args : List ArgumentInstruction) (live : s.ms = none) (atPC : s.rip = base + BitVec.ofNat 64 pc) :
    blockObservation (argumentInstructions pc args) s = argumentEvents base pc args := by
  induction args generalizing s pc with
  | nil => rfl
  | cons a tail ih =>
    have noData : Crypto.BlsFpNeg.X86_64.localAccesses s (a.code pc) = some [] := by
      obtain ⟨_, arg, _⟩ := a
      cases arg <;> rfl
    simp only [argumentInstructions, argumentEvents, blockObservation, noData, Option.getD_some, atPC]
    rw [stepArgument a base pc s live atPC]
    apply congrArg (List.cons _)
    exact ih _ _ live rfl

theorem arguments_fold (args : List ArgumentInstruction) (prepend : List Instr) (pc : Nat) :
    (args.foldl (fun (code, atPC) arg =>
      (code ++ [arg.code atPC], atPC + arg.width)) (prepend, pc)).1 =
      prepend ++ argumentInstructions pc args := by
  induction args generalizing prepend pc with
  | nil => simp [argumentInstructions]
  | cons a tail ih => rw [List.foldl_cons, ih, List.append_assoc]; rfl

theorem fieldStage_arguments_paired {base : Val} {s t : Cpu} (i : Fin fieldStages.size)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (pcS : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
    (pcT : t.rip = base + BitVec.ofNat 64 (stageAt i).startPC) :
    blockObservation (stageAt i).arguments s = blockObservation (stageAt i).arguments t := by
  unfold FieldStage.arguments
  rw [arguments_fold, List.nil_append, argumentEvents_observed _ _ _ _ liveS pcS,
    argumentEvents_observed _ _ _ _ liveT pcT]

structure FieldCallArguments (base : Val) (field : FieldStage) (before ready : Cpu) : Prop where
  arguments : field.args.map (fun arg => ready.regs.get arg.destination) =
    field.args.map (fun arg => arg.argument.address base before)
  rip : ready.rip = base + BitVec.ofNat 64 field.callPC
  stack : ready.regs.get .rsp = before.regs.get .rsp
  output : ready.regs.get .rbx = before.regs.get .rbx
  sign : ready.regs.get .rbp = before.regs.get .rbp
  selected : ready.regs.get .r12 = before.regs.get .r12
  memory : ready.mem = before.mem
  live : ready.ms = none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem fieldStage_arguments_effect (i : Fin fieldStages.size) (base : Val) (s : Cpu)
    (live : s.ms = none) (atPC : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC) :
    FieldCallArguments base (stageAt i) s (run (stageAt i).arguments s) := by
  unfold FieldStage.arguments
  rw [arguments_fold, List.nil_append, runArgumentInstructions_effect base _ _ _ live atPC]
  fin_cases i <;> constructor <;> simp (config := {decide := true})
    [stageAt, fieldStages, runArgumentInstructions, Argument.address, Regs.get_set_ne, Regs.get_set_same, live]

private theorem argumentGrants (args : List ArgumentInstruction) (pc : Nat) (s : Cpu) (auth : Authority) :
    observedDataGrants auth (argumentInstructions pc args) s := by
  induction args generalizing pc s with
  | nil => trivial
  | cons a rest ih =>
    change (∃ events, Crypto.BlsFpNeg.X86_64.localAccesses s (a.code pc) = some events ∧ _) ∧ _
    refine ⟨⟨[], ?_, by simp⟩, ih _ _⟩
    obtain ⟨_, arg, _⟩ := a
    cases arg <;> rfl

set_option maxRecDepth 16000 in
private theorem callCertificates :
    ∀ i : Fin fieldStages.size,
      let field := stageAt i
      checkedFragment decode instructions field.startPC field.arguments = true ∧
      decodeAt decode instructions field.callPC = some field.callInstruction ∧
      field.callPC + 5 ≤ byteLength instructions ∧ field.callPC < 2^64 := by
  decide +kernel

theorem fieldStage_prepare {base : Val} {s : Cpu} {auth : Authority} (i : Fin fieldStages.size)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base auth) :
    MachineSeedAccess decode instructions base auth s (stageAt i).arguments := by
  apply fragmentPlacement_fromText (callCertificates i).1 pc code rights
  · unfold FieldStage.arguments
    rw [arguments_fold, List.nil_append]
    exact argumentGrants _ _ _ _
  · exact (fieldStage_arguments_effect i base s live pc).live

theorem fieldStage_call {base : Val} {s : Cpu} {auth : Authority} (i : Fin fieldStages.size)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
    (text : loaded instructions base s) (rights : CodeAuthority instructions base auth)
    (target : canonical ((stageAt i).target base) = true)
    (stack : ∀ p, Crypto.X86_64.DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ auth.writable p) :
    let field := stageAt i
    let ready := run field.arguments s
    let entered := step field.callInstruction ready
    MachineSeedCallView decode instructions base auth ready entered field.displacement ∧
      entered.rip = field.target base ∧
      entered.mem.readSize .q (entered.regs.get .rsp) = field.resume base ∧
      entered.regs.get .rsp = s.regs.get .rsp - 8#64 := by
  let field := stageAt i
  let ready := run field.arguments s
  have args := fieldStage_arguments_effect i base s live pc
  have layout := (callCertificates i).2
  have readyText : loaded instructions base ready := by
    intro j inside
    rw [show ready.mem = s.mem from args.memory]
    exact text j inside
  have next : ready.rip + 5#64 = field.resume base := by
    rw [show ready.rip = _ from args.rip, FieldStage.resume, BitVec.ofNat_add, BitVec.add_assoc]
  have land : ready.rip + 5#64 + field.displacement = field.target base := by
    rw [next, FieldStage.resume, FieldStage.displacement, FieldStage.target]
    bv_omega
  have place : SeedCallPlacement instructions base auth ready field.callPC field.displacement := by
    refine ⟨args.rip, readyText, args.live, ⟨?_, ?_⟩, land.symm ▸ target⟩
    · rintro _ ⟨j, fit, rfl⟩
      change j < 5 at fit
      rw [show ready.rip = _ from args.rip, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.code _ (by omega)
    · intro a member p byte
      rw [seedCallAccess, List.mem_singleton] at member
      subst a
      rw [show ready.regs.get .rsp = _ from args.stack] at byte
      exact stack _ byte
  have call := machineSeedCall_replays decode instructions base auth ready field.callPC field.displacement
    layout.2.2 layout.1 place
  exact ⟨call, call.pc.trans land, call.returnWord.trans next,
    call.stack.trans (congrArg (fun x : Val => x - 8#64) args.stack)⟩

end Crypto.Ed25519.PointDecode.X86_64
