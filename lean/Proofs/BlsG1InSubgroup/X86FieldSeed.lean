import Proofs.BlsG1InSubgroup.X86FieldValues
import Proofs.BlsG1InSubgroup.EncodedComparison
import Proofs.BlsG1Add.Predicates

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (pointValue coordinates decode readPoint)
open Crypto.BlsG1Double.Standard.X86_64 (words_view)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1 blsX)

set_option maxRecDepth 16000

def initialValues (p q : G1 Fp) : Values
  | .input off => if off = 0 then some p.x else if off = 48 then some p.y else if off = 96 then some p.z else none
  | .work off => if off = 0 then some q.x else if off = 48 then some q.y else if off = 96 then some q.z else none
  | .beta => some G1.beta

theorem initial_values {base : Val} {s : Cpu} {p q : G1 Fp}
    (input : pointValue (byteView s.mem) (s.regs.get .rbx) = coordinates p)
    (product : pointValue (byteView s.mem) (s.regs.get .rsp) = coordinates q)
    (beta : fieldValue (byteView s.mem) (betaRegion base).base = fromFp G1.beta) :
    Realizes base s (initialValues p q) := by
  intro operand _ v known
  have x := congrArg (fun r : Nat × Nat × Nat => r.1) input
  have y := congrArg (fun r : Nat × Nat × Nat => r.2.1) input
  have z := congrArg (fun r : Nat × Nat × Nat => r.2.2) input
  have X := congrArg (fun r : Nat × Nat × Nat => r.1) product
  have Y := congrArg (fun r : Nat × Nat × Nat => r.2.1) product
  have Z := congrArg (fun r : Nat × Nat × Nat => r.2.2) product
  cases operand with
  | point off =>
    by_cases h0 : off = 0#64
    · subst off
      have represented : p.x = v := Option.some.inj known
      rw [← represented]
      simpa only [FieldAddress.value,BitVec.add_zero] using x
    by_cases h1 : off = 48#64
    · subst off
      have represented : p.y = v := Option.some.inj known
      rw [← represented]
      exact y
    by_cases h2 : off = 96#64
    · subst off
      have represented : p.z = v := Option.some.inj known
      rw [← represented]
      exact z
    · simp [initialValues,FieldAddress.slot,h0,h1,h2] at known
  | stack off width =>
    by_cases h0 : off = 0#64
    · subst off
      have represented : q.x = v := Option.some.inj known
      rw [← represented]
      simpa only [FieldAddress.value,BitVec.add_zero] using X
    by_cases h1 : off = 48#64
    · subst off
      have represented : q.y = v := Option.some.inj known
      rw [← represented]
      exact Y
    by_cases h2 : off = 96#64
    · subst off
      have represented : q.z = v := Option.some.inj known
      rw [← represented]
      exact Z
    · simp [initialValues,FieldAddress.slot,h0,h1,h2] at known
  | beta =>
    have represented : G1.beta = v := Option.some.inj known
    rw [← represented]
    exact beta

def Probe.operand : Probe → FieldAddress
  | .inputZ => .point 96
  | .productZ => .stack 96 5
  | .sum => .stack 144 8

theorem probe_replay {adx : Bool} {base : Val} (c : Invocation adx base)
    {s : Cpu} {prior : List Event} (prefixRun : LinkedReplay (linkedFamily adx base) c.clipped c.cpu prior s)
    (p : Probe) (pc : s.rip = base + BitVec.ofNat 64 p.start) (live : s.ms = none)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64)
    (point : s.regs.get .rbx = c.cpu.regs.get .rdi) (beta : (betaRegion base).Valid) :
    LinkedReplay (linkedFamily adx base) c.clipped s (wrapperEvents p.code s) (execute p.code s) ∧
      ProbeEffect p s (execute p.code s) := by
  have fit : p.operand.fixedWindow := by cases p <;> simp [Probe.operand,FieldAddress.fixedWindow]
  obtain ⟨valid,grant,_⟩ := p.operand.window_resources c stack point beta fit
  have pos : (p.operand.region base s).base = s.regs.get p.source + p.offset := by cases p <;> rfl
  have reads : ∀ j < 48, canonical (s.regs.get p.source + p.offset + BitVec.ofNat 64 j) = true ∧
      c.clipped.readable (s.regs.get p.source + p.offset + BitVec.ofNat 64 j) := by
    intro j inside
    rw [← pos]
    exact grant _ (caller_region_contains_offset _ valid j (by cases p <;> exact inside))
  have effect := p.effect s live
  obtain ⟨_,path,_,obs⟩ := wrapper_replay (checked_probe adx p) pc
    (c.image_after prefixRun .wrapper) (c.code_rights .wrapper)
    (wrapper_data_of_grants (p.data s c.clipped live reads)) effect.live
  exact ⟨obs ▸ lift_wrapper path,effect⟩

theorem probe_zero {p : Probe} {base : Val} {s t : Cpu} {x : Fp}
    (effect : ProbeEffect p s t) (encoded : fieldValue (byteView s.mem) (p.operand.value base s) = fromFp x) :
    (t.regs.get .rax == 0#64) = FieldOps.isZero x := by
  have pos : p.operand.value base s = s.regs.get p.source + p.offset := by cases p <;> rfl
  have memory : Crypto.BlsFpMul.X86_64.readLimbs s.mem (p.operand.value base s) =
      readWords (byteView s.mem) (p.operand.value base s) := by
    rw [← words_view]
    rfl
  rw [effect.reduced,← pos,memory]
  have zero := Crypto.BlsG1Add.zero_reduce (readWords (byteView s.mem) (p.operand.value base s))
  change ((readWords (byteView s.mem) (p.operand.value base s)).orReduce == 0#64) = _ at zero
  rw [zero,show (readWords (byteView s.mem) (p.operand.value base s)).value = fromFp x from encoded,encoded_zero]

#print axioms initial_values
#print axioms probe_replay
#print axioms probe_zero

end Crypto.BlsG1InSubgroup.X86_64
