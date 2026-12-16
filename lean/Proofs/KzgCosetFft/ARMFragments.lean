import Proofs.KzgCosetFft.ARMWrapper
import Proofs.KzgCosetFft.ARMLayout
set_option autoImplicit false

namespace Crypto.Kzg.CosetFft.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)

open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.X25519.Mul.ARM64 (mov movz)


set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
theorem jump {base : Word} {s : State} {off : Nat} {op : Instr}
    (decoded : Crypto.Poly1305.ARM64.decodeAt image off = some op)
    (allowed : Crypto.ARM64.Linked.Operation op)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2^64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running)
    (nextLive : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have offset : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (imageAt base .wrapper).fetch s.pc = some op := by
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact decoded
  exact .step (routine := .wrapper) allowed live declared (loaded_fetch_of_fetch loaded declared)
    (.nil _ nextLive)


open Crypto.Poly1305.ARM64 (checkStraightLine)
theorem straight {base : Word} {s : State} {site : Nat} {ops : List Instr}
    (checked : checkStraightLine image site ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 site)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events,path⟩ := fragment_replay checked pc loaded live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := imageAt base) (routine := Code.wrapper) path (checkStraightLine_permitted checked)

theorem dispatch {base : Word} {s : State} (pc : s.pc = base)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (save : SaveGrants s) (inv : Bool)
    (read : (frameMem s 96).canRead (s.readReg64 .x3) 8 = true)
    (flag : (frameMem s 96).read64 (s.readReg64 .x3) = if inv then 1#64 else 0#64) :
    LinkedExecution (imageAt base) s (decodedEvents (enterCode ++ [branch]) s) (dispatched s inv) := by
  have effect := enter_effect s save inv read flag
  have first := straight fragments.1 (base := base) (s := s) (by simpa using pc) loaded
    (by rw [effect];exact live)
  rw [Crypto.HMACSHA256.ARM64.decodedEvents_append,effect]
  rw [effect] at first
  have tail := jump fragments.2.1 (.localStep (by decide)) (base := base)
    (s := ((saved s).writeReg64 .x9 (if inv then 1#64 else 0#64)).advancePC)
    (by change s.pc + 44#64 + 4#64 = _;rw [pc,BitVec.add_assoc];rfl)
    (by decide) (first.keeps_code loaded) live (by rw [dispatch_effect]; exact live)
  rw [dispatch_effect] at tail
  exact first.append tail

def forwardEntry (base : Word) (s : State) := ((firstShiftReady base s).writeReg64 .lr (base + 60#64)).setPC (shiftBase base)
def forwardCode := firstShift ++ [call arm64ShiftDelta 56]

theorem forward_path {base : Word} {s : State} (pc : s.pc = base + 52#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents forwardCode s) (forwardEntry base s) := by
  have effect := firstShift_effect base s pc
  have head := straight fragments.2.2.1 pc loaded (by rw [effect];exact live)
  rw [effect] at head
  rw [forwardCode,Crypto.HMACSHA256.ARM64.decodedEvents_append,effect]
  have site : (firstShiftReady base s).pc = base + BitVec.ofNat 64 56 := rfl
  have edge : execute (call arm64ShiftDelta 56) (firstShiftReady base s) = forwardEntry base s := by
    rw [call,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have tail := jump fragments.2.2.2.1 (.call _) site (by decide) (head.keeps_code loaded) live (by rw [edge];exact live)
  rw [edge] at tail
  exact head.append tail

def transformEntry (base : Word) (s : State) := ((secondFftReady base s).writeReg64 .lr (base + 80#64)).setPC (fftBase base)
def transformCode := secondFft ++ [call arm64FftDelta 76]

theorem transform_path {base : Word} {s : State} (pc : s.pc = base + 60#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents transformCode s) (transformEntry base s) := by
  have effect := secondFft_effect base s pc
  have head := straight fragments.2.2.2.2.1 pc loaded (by rw [effect];exact live)
  rw [effect] at head
  rw [transformCode,Crypto.HMACSHA256.ARM64.decodedEvents_append,effect]
  have site : (secondFftReady base s).pc = base + BitVec.ofNat 64 76 := rfl
  have edge : execute (call arm64FftDelta 76) (secondFftReady base s) = transformEntry base s := by
    rw [call,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have tail := jump fragments.2.2.2.2.2.1 (.call _) site (by decide) (head.keeps_code loaded) live (by rw [edge];exact live)
  rw [edge] at tail
  exact head.append tail

def inverseEntry (base : Word) (s : State) := (s.writeReg64 .lr (base + 88#64)).setPC (fftBase base)
def inverseCode := [call arm64FftDelta 84]

theorem inverse_path {base : Word} {s : State} (pc : s.pc = base + 84#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents inverseCode s) (inverseEntry base s) := by
  have site : s.pc = base + BitVec.ofNat 64 84 := pc
  have edge : execute (call arm64FftDelta 84) s = inverseEntry base s := by
    rw [call,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have tail := jump fragments.2.2.2.2.2.2.2.1 (.call _) site (by decide) loaded live (by rw [edge];exact live)
  rw [edge] at tail
  exact tail

def scaleEntry (base : Word) (s : State) := ((secondShiftReady base s).writeReg64 .lr (base + 104#64)).setPC (shiftBase base)
def scaleCode := secondShift ++ [call arm64ShiftDelta 100]

theorem scale_path {base : Word} {s : State} (pc : s.pc = base + 88#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents scaleCode s) (scaleEntry base s) := by
  have effect := secondShift_effect base s pc
  have head := straight fragments.2.2.2.2.2.2.2.2.1 pc loaded (by rw [effect];exact live)
  rw [effect] at head
  rw [scaleCode,Crypto.HMACSHA256.ARM64.decodedEvents_append,effect]
  have site : (secondShiftReady base s).pc = base + BitVec.ofNat 64 100 := rfl
  have edge : execute (call arm64ShiftDelta 100) (secondShiftReady base s) = scaleEntry base s := by
    rw [call,call_state,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have tail := jump fragments.2.2.2.2.2.2.2.2.2.1 (.call _) site (by decide) (head.keeps_code loaded) live (by rw [edge];exact live)
  rw [edge] at tail
  exact head.append tail

theorem skip_path {base : Word} {s : State} (pc : s.pc = base + 80#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents [skip] s) (s.setPC (base + 104#64)) := by
  have edge : execute skip s = s.setPC (base + 104#64) := by
    change s.setPC (s.pc + 24#64) = _
    rw [pc,BitVec.add_assoc]
    rfl
  have t := jump fragments.2.2.2.2.2.2.1 (.localStep (by decide)) pc (by decide) loaded live (by rw [edge]; exact live)
  rw [edge] at t
  exact t

end Crypto.Kzg.CosetFft.ARM64
