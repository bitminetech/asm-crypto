import Proofs.HMACSHA256.X86AcceleratedKeyShort
import Proofs.HMACSHA256.X86ScalarKeyLong
import Proofs.HMACSHA256.X86AcceleratedKeyLong

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open KeyProfile

def ProfileSerialSteps (fast : Bool) (os : System) (base : Val) (s out : Cpu) (input : ByteList)
    (extent : Nat) (authority : Authority) : Prop :=
  let routine := x86Key os fast
  let allowed := profileKeyAuthority fast os base s extent authority
  let target := relocatedKeyTarget os fast base
  (input.bytes.size ≤ 64 ∧ ProfileRoutineSteps routine base allowed s (acceleratedKeyShortEvents base s input) out) ∨
    (64 < input.bytes.size ∧ ∃ entered returned,
      ProfileRoutineSteps routine base allowed s
        (keyFrontEvents (acceleratedKeyModelBase base) s ++ profileKeyInvokeEvents fast os base (s.regs.get .rsp - 56#64))
        entered ∧
      (if fast then
        ∃ hashed, Crypto.X86_64.SHA.runObserved target (Crypto.X86_64.SHA.nativeCallCode input.bytes).length entered =
          some (returned, hashed)
      else ObservedExecution target entered (callEvents target entered input) returned) ∧
      ProfileRoutineSteps routine base allowed returned (frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64)) out)

def ProfileSerialResult (fast : Bool) (s out : Cpu) (input : ByteList) : Prop :=
  out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
  out.ms = none ∧ out.flags.df = s.flags.df ∧ out.regs.get .rax = 0 ∧
  (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
  (∀ i : Fin 64, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (hmacKey input)[i.val].toBitVec) ∧
  (∀ p, ¬ (profileKeyFrame fast s).Contains p → ¬ (keyOutput s).Contains p → out.mem.read p = s.mem.read p)

theorem profile_key_full_serial (fast : Bool) (os : System) (base : Val) (s : Cpu) (input : ByteList)
    (extent : Nat) (authority : Authority) (caller : ProfileKeyCaller fast os base s input extent authority) :
    ∃ out, ProfileSerialSteps fast os base s out input extent authority ∧ ProfileSerialResult fast s out input := by
  by_cases short : input.bytes.size ≤ 64
  · obtain ⟨out, run, result⟩ := profile_key_short_first_return fast os base s input extent authority caller short
    exact ⟨out, .inl ⟨short, run⟩, result⟩
  · have long := Nat.lt_of_not_ge short
    cases fast with
    | false =>
      obtain ⟨_, entered, after, out, _, pre, _, _, _, _, _, _, hashed, post, result⟩ :=
        scalar_key_long_first_return os base s input extent authority caller long
      exact ⟨out, .inr ⟨long, entered, after, pre, hashed.publicTrace ▸ hashed.execution, post⟩, result⟩
    | true =>
      obtain ⟨_, entered, after, out, events, pre, _, _, _, _, _, _, hashed, _, _, post, result⟩ :=
        accelerated_key_long_first_return os base s input extent authority caller long
      exact ⟨out, .inr ⟨long, entered, after, pre, ⟨events, hashed⟩, post⟩, result⟩

end Crypto.HMACSHA256.X86_64
