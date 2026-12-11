import Proofs.X25519Invert.ARM64Round

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported

def runLoop : (index : Nat) → index < 255 → Arm64.State → Arm64.State
  | 0, fit, s => runRound s ⟨0, fit⟩
  | n + 1, fit, s => runLoop n (by omega) (runRound s ⟨n + 1, fit⟩)

def LoopResources : (index : Nat) → index < 255 → Arm64.State → Prop
  | 0, fit, s => RoundResources s ⟨0, fit⟩
  | n + 1, fit, s =>
    RoundResources s ⟨n + 1, fit⟩ ∧ LoopResources n (by omega) (runRound s ⟨n + 1, fit⟩)

def loopEvents : (index : Nat) → index < 255 → Arm64.State → List InstructionObservation
  | 0, fit, s => roundEvents s ⟨0, fit⟩
  | n + 1, fit, s => roundEvents s ⟨n + 1, fit⟩ ++ loopEvents n (by omega) (runRound s ⟨n + 1, fit⟩)

theorem loop_trace {base : BitVec 64} (s : Arm64.State) (index : Nat) (fit : index < 255)
    (pc : s.pc = base + 0x38#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 index)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : LoopResources index fit s) :
    LinkedReplay base s (loopEvents index fit s) (runLoop index fit s) ∧
      (runLoop index fit s).pc = base + 0x88#64 := by
  induction index generalizing s with
  | zero =>
    obtain ⟨path, finish, _⟩ := round_trace s ⟨0, fit⟩ pc counter loaded mulLoaded live resources
    exact ⟨path, by simpa using finish⟩
  | succ n ih =>
    obtain ⟨res, rest⟩ := resources
    obtain ⟨path, nextPC, nextCounter⟩ :=
      round_trace s ⟨n + 1, fit⟩ pc counter loaded mulLoaded live res
    have next : (runRound s ⟨n + 1, fit⟩).readReg64 .x20 = BitVec.ofNat 64 n := by
      rw [nextCounter, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨tail, exit⟩ := ih _ (by omega) (by simpa using nextPC) next
      (path.keeps_code loaded) (path.keeps_code mulLoaded) path.final_running rest
    exact ⟨path.append tail, exit⟩

theorem loop_replay {base : BitVec 64} (s : Arm64.State) (index : Nat) (fit : index < 255)
    (pc : s.pc = base + 0x38#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 index)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : LoopResources index fit s) :
    (∃ events, LinkedReplay base s events (runLoop index fit s)) ∧
      (runLoop index fit s).pc = base + 0x88#64 := by
  obtain ⟨path, exit⟩ := loop_trace s index fit pc counter loaded mulLoaded live resources
  exact ⟨⟨_, path⟩, exit⟩

theorem loop_status {base : BitVec 64} (s : Arm64.State) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x38#64) (counter : s.readReg64 .x20 = BitVec.ofNat 64 n)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (res : LoopResources n fits s) :
    (runLoop n fits s).readReg64 .x0 = 0#64 := by
  induction n generalizing s with
  | zero => exact final_round_status s pc counter loaded mulLoaded live res
  | succ n ih =>
    obtain ⟨round, further⟩ := res
    obtain ⟨⟨_, path⟩, nextPC, nextCounter⟩ :=
      round_replay s ⟨n + 1, fits⟩ pc counter loaded mulLoaded live round
    have next : (runRound s ⟨n + 1, fits⟩).readReg64 .x20 = BitVec.ofNat 64 n := by
      rw [nextCounter, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    exact ih _ (by omega) (by simpa using nextPC) next
      (path.keeps_code loaded) (path.keeps_code mulLoaded) path.final_running further

end Crypto.X25519.Invert.ARM64
