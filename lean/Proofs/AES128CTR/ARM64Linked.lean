import Proofs.AES128CTR.ARM64RejectReplay
import Proofs.AES128CTR.ARM64EmptyReplay
import Proofs.Poly1305.ARM64Linked
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay routineImage decodeAt checkStraightLine checkStraightLine_permitted fragment_replay
  LinkedOperation localInstruction local_codeLoaded local_permissions local_keeps_read call_state run_append)

inductive CtrRoutine
  | wrapper | expand | xor | encrypt | bitslice | sbox | mix
  deriving DecidableEq

def CtrRoutine.offset : CtrRoutine → Nat
  | .wrapper => ctrOffset
  | .expand => expandOffset
  | .xor => ctrXorOffset
  | .encrypt => encrypt4Offset
  | .bitslice => bitsliceOffset
  | .sbox => sboxOffset
  | .mix => mixOffset

def CtrRoutine.bytes : CtrRoutine → List (Array UInt8)
  | .wrapper => ctrInstructions
  | .expand => expandInstructions
  | .xor => ctrXorInstructions
  | .encrypt => encrypt4Instructions
  | .bitslice => bitsliceInstructions
  | .sbox => sboxInstructions
  | .mix => mixInstructions

def CtrRoutine.address (r : CtrRoutine) (base : BitVec 64) := base + BitVec.ofNat 64 r.offset
def CtrRoutine.program (r : CtrRoutine) (base : BitVec 64) := routineImage r.bytes (r.address base)
def CtrRoutine.decode (r : CtrRoutine) (off : Nat) := decodeAt (routineImage r.bytes) off

def CtrCodeLoaded (base : BitVec 64) (m : Arm64.Memory) : Prop := ∀ r : CtrRoutine, (r.program base).CodeLoaded m

inductive CtrNativeRun (base : BitVec 64) : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil (s : Arm64.State) (running : s.status = .Running) : CtrNativeRun base s [] s
  | step {s t : Arm64.State} {op : Arm64.Instr} {routine : CtrRoutine} {events : List InstructionObservation}
      (allowed : LinkedOperation op) (running : s.status = .Running)
      (expected : (routine.program base).fetch s.pc = some op)
      (fetched : (routine.program base).fetchMem s.mem s.pc = some op)
      (rest : CtrNativeRun base (execute op s) events t) :
      CtrNativeRun base s (instructionObservation op s :: events) t

theorem CtrNativeRun.append {base : BitVec 64} {s mid out : Arm64.State} {left right : List InstructionObservation}
    (front : CtrNativeRun base s left mid) (back : CtrNativeRun base mid right out) :
    CtrNativeRun base s (left ++ right) out := by
  induction front with
  | nil => exact back
  | step allowed live expected fetched _ ih => exact .step allowed live expected fetched (ih back)

theorem CtrNativeRun.keeps_code {base : BitVec 64} {s t : Arm64.State} {events : List InstructionObservation}
    (run : CtrNativeRun base s events t) (loaded : CtrCodeLoaded base s.mem) : CtrCodeLoaded base t.mem := by
  induction run with
  | nil => exact loaded
  | @step s t op routine events allowed _ _ _ _ ih =>
    apply ih
    intro r
    cases allowed with
    | localStep form => exact local_codeLoaded op form s (loaded r)
    | call disp => rw [call_state]; exact loaded r

theorem CtrNativeRun.keeps_permissions {base : BitVec 64} {s t : Arm64.State} {events : List InstructionObservation}
    (run : CtrNativeRun base s events t) (p : BitVec 64) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t op routine events allowed _ _ _ _ ih =>
    cases allowed with
    | localStep form => exact ih.trans (local_permissions op form s p)
    | call disp => exact ih.trans (by rw [call_state]; rfl)

theorem CtrNativeRun.keeps_read {base : BitVec 64} {s t : Arm64.State} {events : List InstructionObservation}
    (run : CtrNativeRun base s events t) (p : BitVec 64) (n : Nat)
    (readable : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact readable
  | @step s t op routine events allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep form => exact local_keeps_read op form s p n readable
    | call disp => rw [call_state]; exact readable

theorem CtrNativeRun.keeps_write {base : BitVec 64} {s t : Arm64.State} {events : List InstructionObservation}
    (run : CtrNativeRun base s events t) (p : BitVec 64) (n : Nat) : t.mem.canWrite p n = s.mem.canWrite p n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, run.keeps_permissions, ih]

theorem CtrNativeRun.of_replay {base : BitVec 64} {routine : CtrRoutine} {s t : Arm64.State}
    {ops : List Arm64.Instr} {events : List InstructionObservation}
    (run : Replay (routine.program base) s ops events t) (allowed : ops.all localInstruction = true) :
    CtrNativeRun base s events t := by
  induction run with
  | nil s live => exact .nil _ live
  | step live expected fetched _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact .step (.localStep allowed.1) live expected fetched (ih allowed.2)

theorem CtrNativeRun.machine_steps {base : BitVec 64} {s t : Arm64.State} {events : List InstructionObservation}
    (run : CtrNativeRun base s events t) : Arm64.Steps (Arm64.Program.ofSvc Arm64.noSyscalls) s t := by
  induction run with
  | nil s _ => exact .refl s
  | @step s t op routine events allowed live expected fetched _ ih =>
    have fetch : (Arm64.Program.ofSvc Arm64.noSyscalls).fetchMem s.mem s.pc = some op := fetched
    have step : (Arm64.Program.ofSvc Arm64.noSyscalls).evalInst op s = execute op s := by
      cases allowed with
      | call displacement => rfl
      | localStep form =>
        cases op <;> simp only [localInstruction, Crypto.ARM64.Imported.permittedInstruction,
          Crypto.Poly1305.ARM64.extraScalar, Bool.or_eq_true, Bool.false_eq_true, false_or] at form <;> rfl
    refine .step (.exec live fetch) ?_
    rwa [step]

theorem native_fragment {base : BitVec 64} {routine : CtrRoutine} {s : Arm64.State} {off : Nat} {ops : List Arm64.Instr}
    (checked : checkStraightLine (routineImage routine.bytes) off ops = true)
    (pc : s.pc = routine.address base + BitVec.ofNat 64 off) (loaded : CtrCodeLoaded base s.mem)
    (live : (runDecoded ops s).status = .Running) :
    ∃ events, CtrNativeRun base s events (runDecoded ops s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc (loaded routine) live
  exact ⟨events, CtrNativeRun.of_replay (routine := routine) replay (checkStraightLine_permitted checked)⟩

theorem native_call {base : BitVec 64} {caller callee : CtrRoutine} {s : Arm64.State} {site : Nat} {d : BitVec 64}
    (pc : s.pc = caller.address base + BitVec.ofNat 64 site) (bound : site < 2 ^ 64)
    (loaded : CtrCodeLoaded base s.mem) (live : s.status = .Running)
    (opcode : caller.decode site = some (.bl d))
    (relocation : BitVec.ofNat 64 caller.offset + (BitVec.ofNat 64 site + d) = BitVec.ofNat 64 callee.offset) :
    let called := execute (.bl d) s
    CtrNativeRun base s [instructionObservation (.bl d) s] called ∧ called.pc = callee.address base ∧
      called.readReg64 .lr = caller.address base + BitVec.ofNat 64 (site + 4) ∧ called.mem = s.mem := by
  have relative : (s.pc - caller.address base).toNat = site := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have declared : (caller.program base).fetch s.pc = some (.bl d) := by
    change ((caller.program base).readWordOff (s.pc - caller.address base).toNat).bind Arm64.decode = _
    rw [relative]
    exact opcode
  have fetched := loaded_fetch_of_fetch (loaded caller) declared
  have running : (execute (.bl d) s).status = .Running := by rw [call_state]; exact live
  refine ⟨.step (.call d) live declared fetched (.nil _ running), ?_, ?_, ?_⟩
  · rw [call_state]
    change s.pc + d = _
    rw [pc, CtrRoutine.address, CtrRoutine.address, BitVec.add_assoc, BitVec.add_assoc, relocation]
  · rw [call_state]
    simp (config := {decide := true}) [Arm64.State.setPC, Arm64.State.writeReg64,
      Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, pc, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [call_state]
    rfl

theorem native_prepared_call {base : BitVec 64} {caller callee : CtrRoutine} {s : Arm64.State}
    {start site : Nat} {setup : List Arm64.Instr} {d : BitVec 64}
    (checked : checkStraightLine (routineImage caller.bytes) start setup = true)
    (pc : s.pc = caller.address base + BitVec.ofNat 64 start)
    (atCall : (runDecoded setup s).pc = caller.address base + BitVec.ofNat 64 site)
    (loaded : CtrCodeLoaded base s.mem) (live : (runDecoded setup s).status = .Running)
    (bound : site < 2 ^ 64) (opcode : caller.decode site = some (.bl d))
    (relocation : BitVec.ofNat 64 caller.offset + (BitVec.ofNat 64 site + d) = BitVec.ofNat 64 callee.offset) :
    let out := runDecoded (setup ++ [.bl d]) s
    (∃ events, CtrNativeRun base s events out) ∧ out.pc = callee.address base ∧
      out.readReg64 .lr = caller.address base + BitVec.ofNat 64 (site + 4) ∧ out.status = .Running := by
  let ready := runDecoded setup s
  obtain ⟨front, prepared⟩ := native_fragment (routine := caller) checked pc loaded live
  obtain ⟨call, destination, link, _⟩ :=
    native_call (caller := caller) (callee := callee) atCall bound (prepared.keeps_code loaded) live opcode relocation
  have running : (execute (.bl d) ready).status = .Running := by rw [call_state]; exact live
  simp only [run_append]
  exact ⟨⟨_, prepared.append call⟩, destination, link, running⟩

end Crypto.AES128CTR.ARM64
