import Proofs.X25519Invert.ARM64RoundValue

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.X25519.Add (Words)

theorem round_chain {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x44#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem) (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : RoundResources s i) {input : Words} {rounds : Nat}
    (saved : savedInput s = input)
    (chain : ProductChain input.bytes rounds (exponent / 2 ^ (i.val + 1)) (accumulator s).bytes) :
    savedInput (runRound s i) = input ∧
      ProductChain input.bytes (rounds + 1) (exponent / 2 ^ i.val) (accumulator (runRound s i)).bytes := by
  let e := exponent / 2 ^ i.val
  have half : e / 2 = exponent / 2 ^ (i.val + 1) := by
    unfold e
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have continued : ProductChain input.bytes rounds (e / 2) (accumulator s).bytes := half.symm ▸ chain
  have bit : exponent.testBit i.val = decide (e % 2 = 1) :=
    Nat.testBit_eq_decide_div_mod_eq
  obtain ⟨sameInput, squared, square, optional⟩ := round_product s i pc index loaded mulLoaded live resources
  refine ⟨sameInput.trans saved, ?_⟩
  cases selected : exponent.testBit i.val
  · have even : e % 2 = 0 := by
      have notOne : e % 2 ≠ 1 := of_decide_eq_false (bit.symm.trans selected)
      omega
    have unchanged : accumulator (runRound s i) = squared := by simpa only [selected, Bool.false_eq_true, if_false] using optional
    rw [unchanged]
    exact .square continued even square
  · have odd : e % 2 = 1 := of_decide_eq_true (bit.symm.trans selected)
    simp only [selected, if_true, saved] at optional
    exact .squareMultiply continued odd square optional

theorem loop_chain {base : BitVec 64} (s : Arm64.State) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x44#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 n)
    (loaded : (image base).CodeLoaded s.mem) (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : LoopResources n fits s) {input : Words} {rounds : Nat}
    (saved : savedInput s = input)
    (chain : ProductChain input.bytes rounds (exponent / 2 ^ (n + 1)) (accumulator s).bytes) :
    ProductChain input.bytes (rounds + (n + 1)) exponent (accumulator (runLoop n fits s)).bytes := by
  induction n generalizing s rounds with
  | zero =>
    have step := (round_chain s ⟨0, fits⟩ pc index loaded mulLoaded live resources saved chain).2
    simpa only [runLoop, Fin.val_zero, pow_zero, Nat.div_one] using step
  | succ n ih =>
    obtain ⟨resource, further⟩ := resources
    obtain ⟨newSaved, newChain⟩ := round_chain s ⟨n + 1, fits⟩ pc index loaded mulLoaded live resource saved chain
    obtain ⟨⟨_, path⟩, nextPC, nextCounter⟩ :=
      round_replay s ⟨n + 1, fits⟩ pc index loaded mulLoaded live resource
    have next : (runRound s ⟨n + 1, fits⟩).readReg64 .x20 = BitVec.ofNat 64 n := by
      rw [nextCounter, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have result := ih _ (by omega) (by simpa using nextPC) next (path.keeps_code loaded)
      (path.keeps_code mulLoaded) path.final_running further newSaved newChain
    change ProductChain input.bytes (rounds + (n + 1 + 1)) exponent
      (accumulator (runLoop n (by omega) (runRound s ⟨n + 1, fits⟩))).bytes
    rwa [show rounds + (n + 1 + 1) = (rounds + 1) + (n + 1) by omega]

theorem loop_inverts {base : BitVec 64} (s : Arm64.State)
    (pc : s.pc = base + 0x44#64) (counter : s.readReg64 .x20 = 254#64)
    (loaded : (image base).CodeLoaded s.mem) (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (exponentLoaded : (exponentImage base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : StackGrants s)
    (initial : EthLib.Base.ByteOrder.ofLE (accumulator s).bytes = 1) :
    let out := runLoop 254 (by decide) s
    (∃ events, LinkedReplay base s events out) ∧ out.pc = base + 0x80#64 ∧
      RepresentsInverse (savedInput s).bytes (accumulator out).bytes := by
  have resources := loop_resources s 254 (by decide) pc counter loaded mulLoaded exponentLoaded live grants
  obtain ⟨path, finish⟩ := loop_replay s 254 (by decide) pc counter loaded mulLoaded live resources
  have start : ProductChain (savedInput s).bytes 0 (exponent / 2 ^ (254 + 1))
      (accumulator s).bytes := .initial initial
  have done := loop_chain s 254 (by decide) pc counter loaded mulLoaded live resources rfl start
  exact ⟨path, finish, done.correct⟩

end Crypto.X25519.Invert.ARM64
