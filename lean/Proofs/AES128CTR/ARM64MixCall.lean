import Proofs.AES128CTR.ARM64MixReplay
import Proofs.AES128CTR.ARM64MixABI

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def mixSelectorLoad : Arm64.Instr := .ldr .W64 .X64 false .x2 (.Offset .x2 0)

def mixSelector (s : Arm64.State) : BitVec 64 := s.mem.read64 (s.readReg64 .x2)

def mixSelected (s : Arm64.State) : Arm64.State := (s.writeReg64 .x2 (mixSelector s)).advancePC

theorem mix_selector_bound :
    checkStraightLine (routineImage mixInstructions) 0 [mixSelectorLoad] = true := by decide +kernel

theorem mix_selector_effect (s : Arm64.State) (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    runDecoded [mixSelectorLoad] s = mixSelected s := by
  simp (config := {decide := true}) [mixSelectorLoad, mixSelected, mixSelector, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.Reg.x2, readable]

theorem mix_selected_mode (s : Arm64.State) :
    mixColumnMode (mixSelected s) = (mixSelector s != 0#64) := by
  simp [mixSelected, mixColumnMode, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x2]

structure MixCallAccess (s : Arm64.State) : Prop where
  selectorRead : s.mem.canRead (s.readReg64 .x2) 8 = true
  selected : MixAccess (mixSelected s)

def executeMixCall (s : Arm64.State) : Arm64.State := executeMix (mixSelected s)

def mixCallEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents [mixSelectorLoad] s ++ mixEvents (mixSelected s)

theorem mix_call_event_bound (s : Arm64.State) : (mixCallEvents s).length ≤ 359 := by
  have body := mix_event_bound (mixSelected s)
  simp only [mixCallEvents, List.length_append, decodedEvents_length, List.length_singleton]
  omega

theorem mix_call_observed (base : BitVec 64) (s : Arm64.State) (access : MixCallAccess s)
    (pc : s.pc = CtrRoutine.mix.address base) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (mixCallEvents s) (executeMixCall s) := by
  have prefixLive : (runDecoded [mixSelectorLoad] s).status = .Running := by
    rw [mix_selector_effect s access.selectorRead]; exact live
  have head := native_observed_fragment (routine := .mix) mix_selector_bound
    (pc.trans (BitVec.add_zero _).symm) loaded prefixLive
  rw [mix_selector_effect s access.selectorRead] at head
  have cursor : (mixSelected s).pc = CtrRoutine.mix.address base + 4#64 := congrArg (· + 4#64) pc
  exact head.append (mix_native_observed base (mixSelected s) access.selected cursor live (head.keeps_code loaded))

theorem mix_call_effect (s : Arm64.State) (access : MixCallAccess s) :
    let out := executeMixCall s
    planeFrom out (mixBuffer s) = mixRound (planeFrom s (mixBuffer s)) (planeFrom s (mixKeyBuffer s)) (mixSelector s != 0#64) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.readReg64 .lr ∧
      (∀ p, 64 ≤ (p - mixBuffer s).toNat → ((mixSelector s != 0#64) = true → 64 ≤ (p - mixStack s).toNat) →
        out.mem.cells p = s.mem.cells p) ∧
      (∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true) ∧
      (∀ p n, s.mem.canWrite p n = true → out.mem.canWrite p n = true) := by
  have effect := mix_execution_effect (mixSelected s) access.selected
  rw [mix_selected_mode] at effect
  exact effect

theorem mix_call_register_frame (s : Arm64.State) : RegisterFrame nativeSaved s (executeMixCall s) := by
  have body := mix_register_frame (mixSelected s)
  refine ⟨fun r kept => (body.regs r kept).trans ?_, body.vectors, body.fpsr, body.threadPointer⟩
  have ne : r ≠ 2#5 := by
    intro eq; subst r
    exact (by decide +kernel : ¬(nativeSaved (2#5).toNat = true)) kept
  simp [mixSelected, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x2, ne]

theorem mix_call_status_zero (s : Arm64.State) : (executeMixCall s).readReg64 .x0 = 0#64 := by
  unfold executeMixCall executeMix
  rw [mix_return_effect]
  simp [Arm64.State.setPC, Crypto.Poly1305.ARM64.releaseLocals, Arm64.State.advancePC,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0]

theorem mix_call_public_trace {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters [0#5, 1#5, 2#5, 30#5] s t) (selector : mixSelector s = mixSelector t)
    (pc : s.pc = CtrRoutine.mix.address base) (accessS : MixCallAccess s) (accessT : MixCallAccess t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    mixCallEvents s = mixCallEvents t := by
  have afterS : (runDecoded [mixSelectorLoad] s).status = .Running := by
    rw [mix_selector_effect s accessS.selectorRead]; exact liveS
  have afterT : (runDecoded [mixSelectorLoad] t).status = .Running := by
    rw [mix_selector_effect t accessT.selectorRead]; exact liveT
  obtain ⟨event, publicOut, _⟩ := public_transfer (i := mixSelectorLoad) (outputs := [0#5, 1#5, 30#5]) (tail := []) same
    (by intro h; cases h) (by decide +kernel : _) afterS afterT
  change PublicRegisters [0#5, 1#5, 30#5] (runDecoded [mixSelectorLoad] s) (runDecoded [mixSelectorLoad] t) at publicOut
  rw [mix_selector_effect s accessS.selectorRead, mix_selector_effect t accessT.selectorRead] at publicOut
  have equalSelected : PublicRegisters [0#5, 1#5, 2#5, 30#5] (mixSelected s) (mixSelected t) := by
    refine ⟨publicOut.pc, publicOut.stack, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact publicOut.values 0 (by decide)
    · exact publicOut.values 1 (by decide)
    · change (mixSelected s).readReg64 .x2 = (mixSelected t).readReg64 .x2
      simp [mixSelected, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x2, selector]
    · exact publicOut.values 30 (by decide)
  have cursor : (mixSelected s).pc = CtrRoutine.mix.address base + 4#64 := congrArg (· + 4#64) pc
  have inner := mix_public_trace equalSelected cursor accessS.selected accessT.selected liveS liveT codeS codeT
  exact congrArg₂ List.append (congrArg (fun e => [e]) event) inner

end Crypto.AES128CTR.ARM64
