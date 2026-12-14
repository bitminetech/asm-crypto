import Models.KzgChallengeProfiles
import Proofs.HMACSHA256.ARM64Guard
import Proofs.HMACSHA256.ARM64Frame
import Proofs.Poly1305.ARM64Replay

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.Challenge.ARM64.Qualified

open Arm64 (Instr State)
open Crypto.ARM64.Imported (carry64_sub_ge runDecoded)
open Crypto.HMACSHA256.ARM64 (branch_step)
open Crypto.Kzg.Challenge.Profiles
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

inductive Profile where
  | linux | linuxSha | windows | windowsSha | macos | macosSha
  | linuxProbe | linuxShaProbe | windowsProbe | windowsShaProbe
  deriving DecidableEq

def Profile.probe : Profile → Linked
  | .linux => linux_arm64_probe
  | .linuxSha => linux_arm64_sha_probe
  | .windows => windows_arm64_probe
  | .windowsSha => windows_arm64_sha_probe
  | .macos => macos_arm64_probe
  | .macosSha => macos_arm64_sha_probe
  | .linuxProbe => linux_arm64_probe
  | .linuxShaProbe => linux_arm64_sha_probe
  | .windowsProbe => windows_arm64_probe
  | .windowsShaProbe => windows_arm64_sha_probe

def Profile.delivery : Profile → Linked
  | .linux => linux_arm64_runner
  | .linuxSha => linux_arm64_sha_runner
  | .windows => windows_arm64_runner
  | .windowsSha => windows_arm64_sha_runner
  | .macos => macos_arm64_probe
  | .macosSha => macos_arm64_sha_probe
  | .linuxProbe => linux_arm64_probe
  | .linuxShaProbe => linux_arm64_sha_probe
  | .windowsProbe => windows_arm64_probe
  | .windowsShaProbe => windows_arm64_sha_probe

def program (image : Linked) (base : BitVec 64) : Arm64.Program :=
  { Arm64.Program.ofSvc Arm64.noSyscalls with
    base := base
    code := image.instructions.toList.map UInt8.toBitVec }

def checkOps : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x10 168 0,
   .moveWide .W64 .MOVK .x10 2 16,
   .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,
   .bCond .CC 156#64]

def setShort : Instr := .moveWide .W64 .MOVZ .x0 1 0

def checksImage (image : Linked) : Prop :=
  (([28, 32, 36, 40, 44] : List Nat).mapM fun off =>
      ((program image 0#64).readWordOff off).bind Arm64.decode) = some checkOps ∧
  ((program image 0#64).readWordOff 200).bind Arm64.decode = some setShort

theorem probe_check (profile : Profile) : checksImage profile.probe := by
  cases profile <;> unfold checksImage <;> decide +kernel

theorem delivery_check (profile : Profile) : checksImage profile.delivery := by
  cases profile <;> unfold checksImage <;> decide +kernel

theorem compare (s : State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0) s =
      (s.setPState (Arm64.AddWithCarry64 (s.readReg64 .x9) (~~~s.readReg64 .x10) true).2).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal,
    Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]

theorem setup (s : State) (read : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    runDecoded (checkOps.take 3) s =
      (((s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x2))).writeReg64 .x10 131240#64).setPC (s.pc + 12#64)) := by
  change s.mem.canRead (s.regs.regs 2#5) 8 = true at read
  simp (config := { decide := true }) [checkOps, runDecoded, Arm64.execInstWithSvc,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x10, read, BitVec.add_assoc]
  funext i
  by_cases hi : i = 10#5 <;> simp [hi]

theorem capacity_effect (s : State) (read : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    let out := runDecoded checkOps s
    out.pc = (if (s.mem.read64 (s.readReg64 .x2)).toNat < 131240 then
      s.pc + 172#64 else s.pc + 20#64) ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let pre := runDecoded (checkOps.take 3) s
  have split : runDecoded checkOps s =
      runDecoded [.addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0, .bCond .CC 156#64] pre := rfl
  dsimp only
  rw [split]
  have before := setup s read
  change pre = _ at before
  have a : pre.readReg64 .x9 = s.mem.read64 (s.readReg64 .x2) := by
    rw [before]
    simp (config := { decide := true }) [Arm64.Reg.x9, Arm64.Reg.x10]
  have b : pre.readReg64 .x10 = 131240#64 := by
    rw [before]
    simp (config := { decide := true }) [Arm64.Reg.x10]
  have pc : pre.pc = s.pc + 12#64 := by rw [before]; rfl
  have mem : pre.mem = s.mem := by rw [before]; rfl
  have sp : pre.sp = s.sp := by rw [before]; rfl
  have live : pre.status = s.status := by rw [before]; rfl
  simp only [runDecoded, compare, branch_step, Arm64.State.advancePC,
    Arm64.State.setPState, Arm64.State.setPC, a, b, pc, mem, sp, live, carry64_sub_ge]
  by_cases under : (s.mem.read64 (s.readReg64 .x2)).toNat < 131240
  · simp [under, Nat.not_le.mpr under, BitVec.add_assoc]
  · simp [under, Nat.le_of_not_gt under, BitVec.add_assoc]

def chunks (image : Linked) : List (Array UInt8) :=
  (List.range 58).map fun i => image.instructions.extract (4 * i) (4 * i + 4)

inductive Segment where
  | enter | capacity | reject
  deriving DecidableEq

def Segment.offset : Segment → Nat
  | .enter => 0
  | .capacity => 28
  | .reject => 200

def Segment.ops : Segment → List Instr
  | .enter => saveCode 96#64
  | .capacity => checkOps
  | .reject => setShort :: restoreCode 96#64

theorem probe_segment (profile : Profile) (segment : Segment) :
    checkStraightLine (routineImage (chunks profile.probe)) segment.offset segment.ops = true := by
  cases profile <;> cases segment <;> decide +kernel

theorem delivery_segment (profile : Profile) (segment : Segment) :
    checkStraightLine (routineImage (chunks profile.delivery)) segment.offset segment.ops = true := by
  cases profile <;> cases segment <;> decide +kernel

theorem delivery_image (profile : Profile) (base : BitVec 64) :
    routineImage (chunks profile.delivery) base = program profile.delivery base := by
  have bytes : (routineImage (chunks profile.delivery) 0#64).code =
      (program profile.delivery 0#64).code := by cases profile <;> decide +kernel
  change { Arm64.Program.ofSvc Arm64.noSyscalls with
    base := base, code := (routineImage (chunks profile.delivery) 0#64).code } = _
  rw [bytes]
  rfl

theorem delivery_replay (profile : Profile) (base : BitVec 64) (segment : Segment)
    (s : State) (atSegment : s.pc = base + BitVec.ofNat 64 segment.offset)
    (loaded : (program profile.delivery base).CodeLoaded s.mem)
    (live : (runDecoded segment.ops s).status = .Running) :
    ∃ events, Replay (program profile.delivery base) s segment.ops events (runDecoded segment.ops s) ∧
      events.length = segment.ops.length := by
  rw [← delivery_image] at loaded ⊢
  obtain ⟨events, replay⟩ := fragment_replay (delivery_segment profile segment) atSegment loaded live
  exact ⟨events, replay, replay.event_count⟩

theorem replay_capacity (profile : Profile) (base : BitVec 64) (s : State)
    (atGuard : s.pc = base + 28#64) (loaded : (program profile.delivery base).CodeLoaded s.mem)
    (ready : s.status = .Running) (read : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    ∃ events out, Replay (program profile.delivery base) s checkOps events out ∧
      events.length = 5 ∧ out.pc = base + (if (s.mem.read64 (s.readReg64 .x2)).toNat < 131240 then
        200#64 else 48#64) ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = .Running := by
  obtain ⟨pc, mem, sp, live⟩ := capacity_effect s read
  obtain ⟨events, replay, steps⟩ := delivery_replay profile base .capacity s atGuard loaded (live.trans ready)
  refine ⟨events, _, replay, steps, ?_, mem, sp, live.trans ready⟩
  change (runDecoded checkOps s).pc = _
  rw [pc, atGuard]
  split <;> simp [BitVec.add_assoc]


#print axioms replay_capacity

end Crypto.Kzg.Challenge.ARM64.Qualified
