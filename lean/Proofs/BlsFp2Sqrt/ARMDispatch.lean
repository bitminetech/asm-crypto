import Proofs.BlsFp2Sqrt.ARMContext

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine
  checkStraightLine_permitted fragment_replay call_state)
private theorem branch_reg (s : State) (d : Address) (r : BitVec 5) (safe : r ≠ 30#5) :
    (execute (.bl d) s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [call_state]
  simp [State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, safe]

def wrapperImage := routineImage arm64Instructions
def called (site : CallSite) (s : State) : State := execute site.call (runDecoded site.prepare s)

theorem dispatch_code (site : CallSite) (member : site ∈ callSites) :
    checkStraightLine wrapperImage site.start site.prepare = true ∧
    decodeAt wrapperImage site.offset = some site.call ∧ site.offset < 508 ∧ site.offset % 4 = 0 := by
  have table : ∀ site ∈ callSites,
      checkStraightLine wrapperImage site.start site.prepare = true ∧
      decodeAt wrapperImage site.offset = some site.call ∧ site.offset < 508 ∧ site.offset % 4 = 0 := by
    decide +kernel
  exact table site member

structure Entered (base : Address) (origin entry : State) (site : CallSite) : Prop where
  pc : entry.pc = atDelta base site.routine.delta
  link : entry.readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 4)
  linkAligned : (entry.readReg64 .lr).toNat % 4 = 0
  live : entry.status = .Running
  pointers : Pointers base origin entry
  arg0 : entry.readReg64 .x0 = site.firstArg.address base origin
  arg1 : site.half = false → entry.readReg64 .x1 = site.secondArg.address base origin
  arg2 : ∀ op, site.thirdArg = some op → entry.readReg64 .x2 = op.address base origin
  half : site.half = true → entry.readReg64 .x1 = (halfArea base).base

structure Dispatch (base : Address) (origin before : State) (site : CallSite)
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) before events (called site before)
  entry : Entered base origin (called site before) site
  memory : (called site before).mem = before.mem
  observations : events = Crypto.HMACSHA256.ARM64.decodedEvents site.prepare before ++
    [instructionObservation site.call (runDecoded site.prepare before)]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 10000 in
private theorem linked_call {base : Address} {s : State} {offset : Nat} {d : Address}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2^64)
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) offset = some (.bl d)) :
    LinkedExecution (imageAt base) s [instructionObservation (.bl d) s] (execute (.bl d) s) := by
  have declared : (imageAt base .wrapper).fetch s.pc = some (.bl d) := by
    have atSite : (s.pc - base).toNat = offset := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact decode
  have after : (execute (.bl d) s).status = .Running := by
    rw [Crypto.Poly1305.ARM64.call_state]
    exact live
  exact .step (routine := .wrapper) (.call _) live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

theorem dispatch {base : Address} {origin before : State} {site : CallSite}
    (held : Pointers base origin before)
    (atSite : before.pc = base + BitVec.ofNat 64 site.start)
    (live : before.status = .Running) (aligned : before.spAligned = true)
    (codeAligned : base.toNat % 4 = 0) (ctx : Context base origin before)
    (member : site ∈ callSites) : ∃ events, Dispatch base origin before site events := by
  obtain ⟨prepCode, callCode, fits, wordAligned⟩ := dispatch_code site member
  let setup := runDecoded site.prepare before
  let delta := BitVec.ofInt 64 (site.routine.delta - site.offset)
  have prep := prepare_effect base site before member atSite aligned
  have active : setup.status = .Running := prep.status.trans live
  have atCall : setup.pc = base + BitVec.ofNat 64 site.offset := prep.pc
  have loaded := ctx.loaded .wrapper
  obtain ⟨trace, replay⟩ := fragment_replay prepCode atSite loaded active
  have walk : LinkedExecution (imageAt base) before trace setup :=
    replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted prepCode)
  have jump := linked_call atCall (by omega : site.offset < 2^64) active (walk.keeps_code loaded) callCode
  have reg (r : BitVec 5) (safe : r ≠ 30#5) :
      (called site before).readReg64 (.gpr r) = setup.readReg64 (.gpr r) :=
    branch_reg setup delta r safe
  have link : (called site before).readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 4) := by
    change (execute (.bl delta) setup).readReg64 .lr = _
    rw [call_state]
    simp [State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
      atCall, BitVec.ofNat_add, BitVec.add_assoc]
  have entry : Entered base origin (called site before) site := by
    refine ⟨?_, link, ?_, active, ?_, ?_, ?_, ?_, ?_⟩
    · change (execute (.bl delta) setup).pc = _
      rw [call_state]
      change setup.pc + delta = _
      rw [atCall]
      unfold delta atDelta
      rw [BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
      congr 2
      omega
    · rw [link, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show site.offset + 4 < 2^64 by omega),
        Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, codeAligned]
      omega
    · exact ⟨(reg 20#5 (by decide)).trans (prep.input.trans held.input),
        (reg 19#5 (by decide)).trans (prep.output.trans held.output),
        (reg 23#5 (by decide)).trans (prep.exponent.trans held.exponent), prep.stack.trans held.work⟩
    · exact (reg 0#5 (by decide)).trans (prep.arg0.trans (held.address _))
    · intro normal
      exact (reg 1#5 (by decide)).trans ((prep.arg1 normal).trans (held.address _))
    · intro op present
      exact (reg 2#5 (by decide)).trans ((prep.arg2 op present).trans (held.address _))
    · intro half
      exact (reg 1#5 (by decide)).trans (prep.half half)
  exact ⟨_, walk.append jump, entry, prep.memory, by rw [replay.decoded_events]; rfl⟩

end Crypto.BlsFp2Sqrt.ARM64
