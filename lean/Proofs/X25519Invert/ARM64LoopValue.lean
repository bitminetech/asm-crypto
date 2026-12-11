import Proofs.X25519Invert.ARM64RoundValue

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.X25519.Add (Words)
open EthLib.Base.ByteOrder (ofLE)

theorem round_value {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x38#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem) (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : RoundResources s i) {input : Words} {rounds : Nat}
    (apart : InputApart s) (saved : savedInput s = input)
    (prior : ofLE (accumulator s).bytes =
      representativeRounds (ofLE input.bytes) rounds (exponent / 2 ^ (i.val + 1))) :
    InputApart (runRound s i) ∧ savedInput (runRound s i) = input ∧
      ofLE (accumulator (runRound s i)).bytes =
        representativeRounds (ofLE input.bytes) (rounds + 1) (exponent / 2 ^ i.val) := by
  let e := exponent / 2 ^ i.val
  have half : e / 2 = exponent / 2 ^ (i.val + 1) := by
    unfold e
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have bit : exponent.testBit i.val = decide (e % 2 = 1) :=
    Nat.testBit_eq_decide_div_mod_eq
  obtain ⟨sep, held, exactValue⟩ := round_product s i pc index loaded mulLoaded live resources apart
  refine ⟨sep, held.trans saved, ?_⟩
  rw [exactValue, saved, prior, ← half, bit, representativeRounds]
  dsimp only
  simp only [decide_eq_true_eq]
  rfl

theorem loop_value {base : BitVec 64} (s : Arm64.State) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x38#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 n)
    (loaded : (image base).CodeLoaded s.mem) (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : LoopResources n fits s) {input : Words} {rounds : Nat}
    (apart : InputApart s) (saved : savedInput s = input)
    (prior : ofLE (accumulator s).bytes =
      representativeRounds (ofLE input.bytes) rounds (exponent / 2 ^ (n + 1))) :
    ofLE (accumulator (runLoop n fits s)).bytes =
      representativeRounds (ofLE input.bytes) (rounds + (n + 1)) exponent := by
  induction n generalizing s rounds with
  | zero =>
    have step := (round_value s ⟨0, fits⟩ pc index loaded mulLoaded live resources apart saved prior).2.2
    simpa only [runLoop, Fin.val_zero, pow_zero, Nat.div_one] using step
  | succ n ih =>
    obtain ⟨resource, further⟩ := resources
    obtain ⟨newApart, newSaved, newValue⟩ :=
      round_value s ⟨n + 1, fits⟩ pc index loaded mulLoaded live resource apart saved prior
    obtain ⟨⟨_, path⟩, nextPC, nextCounter⟩ :=
      round_replay s ⟨n + 1, fits⟩ pc index loaded mulLoaded live resource
    have next : (runRound s ⟨n + 1, fits⟩).readReg64 .x20 = BitVec.ofNat 64 n := by
      rw [nextCounter, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have result := ih _ (by omega) (by simpa using nextPC) next (path.keeps_code loaded)
      (path.keeps_code mulLoaded) path.final_running further newApart newSaved newValue
    change ofLE (accumulator (runLoop n (by omega) (runRound s ⟨n + 1, fits⟩))).bytes =
      representativeRounds (ofLE input.bytes) (rounds + (n + 1 + 1)) exponent
    rwa [show rounds + (n + 1 + 1) = (rounds + 1) + (n + 1) by omega]

theorem loop_inverts {base : BitVec 64} (s : Arm64.State)
    (pc : s.pc = base + 0x38#64) (counter : s.readReg64 .x20 = 254#64)
    (loaded : (image base).CodeLoaded s.mem) (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (exponentLoaded : (exponentImage base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : StackGrants s) (apart : InputApart s)
    (initial : ofLE (accumulator s).bytes = 1) :
    let out := runLoop 254 (by decide) s
    (∃ events, LinkedReplay base s events out) ∧ out.pc = base + 0x88#64 ∧
      ofLE (accumulator out).bytes = representative (savedInput s).bytes := by
  have resources := loop_resources s 254 (by decide) pc counter loaded mulLoaded exponentLoaded live grants
  obtain ⟨path, finish⟩ := loop_replay s 254 (by decide) pc counter loaded mulLoaded live resources
  have start : ofLE (accumulator s).bytes =
      representativeRounds (ofLE (savedInput s).bytes) 0 (exponent / 2 ^ (254 + 1)) := initial
  have done := loop_value s 254 (by decide) pc counter loaded mulLoaded live resources apart rfl start
  exact ⟨path, finish, done⟩

end Crypto.X25519.Invert.ARM64
