import Proofs.HMACSHA256.X86CallSites
import Proofs.HMACSHA256.KeyProfileCalls
import Proofs.X86_64.SHACaller

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.Reference Crypto.Baseline
open KeyProfile
open Crypto.X86_64 (read64_write64)

def relocatedKeyTarget (os : System) (accelerated : Bool) (keyBase : Val) : Val :=
  keyBase + BitVec.ofInt 64 (x86SHAOffset os accelerated)

def relocatedKeyCall (os : System) (accelerated : Bool) (keyBase : Val) (s : Cpu) : Cpu :=
  (s.push .q (s.rip + 5#64)).setRip (relocatedKeyTarget os accelerated keyBase)

theorem relocated_key_call (os : System) (accelerated : Bool) (keyBase : Val) (s : Cpu)
    (pc : s.rip = keyBase + 0x3f#64) (live : s.ms = none)
    (canonicalTarget : canonical (relocatedKeyTarget os accelerated keyBase) = true) :
    runRange (x86Key os accelerated) 0x3f 1 s =
      some (relocatedKeyCall os accelerated keyBase s) := by
  let disp := BitVec.ofInt 64 (x86SHAOffset os accelerated - 0x44)
  have decoded : decodeRange (x86Key os accelerated) 0x3f 1 = some [⟨.call (.rel disp), 5⟩] := by
    cases os <;> cases accelerated <;> decide +kernel
  have target : s.rip + 5#64 + disp = relocatedKeyTarget os accelerated keyBase := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc, relocatedKeyTarget]
    cases os <;> cases accelerated <;> rfl
  unfold runRange
  rw [decoded]
  simp only [Option.map_some, X86.run, List.foldl_cons, List.foldl_nil]
  rw [direct_call s disp live (target.symm ▸ canonicalTarget), target]
  rfl

/-- The relocated CALL and checked SHA-NI callee complete the long-key block.
The return-slot store is part of the modeled CALL. -/
theorem accelerated_key_after_clear (os : System) (keyBase : Val)
    (s : Cpu) (input : ByteList) (extent : Nat) (authority : Authority)
    (pc : s.rip = keyBase + 0x3f#64) (live : s.ms = none) (long : 64 < input.bytes.size)
    (canonicalTarget : canonical (relocatedKeyTarget os true keyBase) = true)
    (shaEntry : Crypto.X86_64.SHA.CallerEntry (relocatedKeyTarget os true keyBase)
      (relocatedKeyCall os true keyBase s) input extent authority)
    (zeros : ∀ i : Fin 64, 32 ≤ i.val →
      (relocatedKeyCall os true keyBase s).mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = 0#8)
    (outsideStack : ∀ i : Fin 64, 32 ≤ i.val →
      128 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i.val -
        Crypto.X86_64.SHA.stackBuffer (relocatedKeyCall os true keyBase s)).toNat) :
    let target := relocatedKeyTarget os true keyBase
    let entered := relocatedKeyCall os true keyBase s
    ∃ out events,
      runRange (x86Key os true) 0x3f 1 s = some entered ∧
      Crypto.X86_64.SHA.runObserved target (Crypto.X86_64.SHA.nativeCallCode input.bytes).length entered =
        some (out, events) ∧
      events.map Crypto.X86_64.SHA.Event.instruction = Crypto.X86_64.SHA.nativeCallCode input.bytes ∧
      Crypto.X86_64.SHA.NativeResult entered out input.bytes ∧ out.rip = keyBase + 0x44#64 ∧
      Crypto.X86_64.SHA.outputBytes out.mem (s.regs.get .rsi) =
        EthLib.Base.packBytes (sha256 input).2 ∧
      (∀ i : Fin 64, 32 ≤ i.val → out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = 0#8) := by
  let entered := relocatedKeyCall os true keyBase s
  obtain ⟨out, events, run, instructions, result, _, _⟩ :=
    Crypto.X86_64.SHA.native_typed_first_return (s := entered) shaEntry
  have destination : entered.regs.get .rsi = s.regs.get .rsi := by
    change ((s.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsi) = _
    simp (config := { decide := true }) only [Regs.get_set_ne]
  have link : entered.mem.readSize .q (entered.regs.get .rsp) = keyBase + 0x44#64 := by
    change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).readSize .q
      ((s.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp) = _
    rw [Regs.get_set_same, read64_write64, pc, BitVec.add_assoc]
    rfl
  refine ⟨out, events, relocated_key_call os true keyBase s pc live canonicalTarget, run, instructions,
    result, result.pc.trans link, ?_, ?_⟩
  · rw [← destination]
    simpa only [sha256, digest, if_neg (Nat.not_le.mpr shaEntry.limit)] using result.digest
  · intro i hi
    have nonDigest (j : Nat) (small : j < 32) :
        s.regs.get .rsi + BitVec.ofNat 64 i.val ≠ entered.regs.get .rsi + BitVec.ofNat 64 j := by
      intro eq
      rw [destination] at eq
      have indices := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i.val < 2^64 by have := i.isLt; omega),
        Nat.mod_eq_of_lt (show j < 2^64 by omega)] at indices
      omega
    exact (result.frame _ (outsideStack i hi) nonDigest).trans (zeros i hi)

end Crypto.HMACSHA256.X86_64
