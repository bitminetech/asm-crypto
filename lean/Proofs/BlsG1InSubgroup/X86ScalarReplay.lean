import Proofs.BlsG1InSubgroup.X86Linked
import Proofs.BlsG1Mul.X86StandardAmbient
import Proofs.BlsG1Mul.X86ADXAmbient

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsG1Mul.Standard.X86_64 (ScalarPublic ScalarResult)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.ChaCha20.X86_64 (execute)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 16000

def scalarCount (adx : Bool) : Nat :=
  if adx then Crypto.BlsG1Mul.Standard.X86_64.ADX.traceBound
  else Crypto.BlsG1Mul.Standard.X86_64.traceBound

def scalarValue (s : Cpu) (p : G1 Fp) : G1 Fp :=
  Crypto.BlsG1Mul.reference (readLimbs s.mem (s.regs.get .rsi)).value p

theorem standard_scalar_pair {base : Val} {a b : Authority} {s t : Cpu}
    (left : Crypto.BlsG1Mul.Standard.X86_64.SerialResources (pointBase base) a s)
    (right : Crypto.BlsG1Mul.Standard.X86_64.SerialResources (pointBase base) b t)
    (same : ScalarPublic s t) (p q : G1 Fp)
    (ps : pointValue (byteView s.mem) (s.regs.get .rdi) = coordinates p)
    (pt : pointValue (byteView t.mem) (t.regs.get .rdi) = coordinates q) :
    ∃ x y events, LinkedReplay (linkedFamily false base) a s events x ∧
      LinkedReplay (linkedFamily false base) b t events y ∧
      ScalarResult s x (scalarValue s p) ∧ ScalarResult t y (scalarValue t q) ∧
      events.length = scalarCount false := by
  obtain ⟨x, y, events, runA, runB, resultA, resultB, count⟩ :=
    Crypto.BlsG1Mul.Standard.X86_64.scalar_serial_pair s t left right same p q ps pt
  exact ⟨x, y, events, lift_scalarStandard runA, lift_scalarStandard runB, resultA, resultB, count⟩

theorem adx_scalar_pair {base : Val} {a b : Authority} {s t : Cpu}
    (left : Crypto.BlsG1Mul.Standard.X86_64.ADX.SerialResources (pointBase base) a s)
    (right : Crypto.BlsG1Mul.Standard.X86_64.ADX.SerialResources (pointBase base) b t)
    (same : ScalarPublic s t) (p q : G1 Fp)
    (ps : pointValue (byteView s.mem) (s.regs.get .rdi) = coordinates p)
    (pt : pointValue (byteView t.mem) (t.regs.get .rdi) = coordinates q) :
    ∃ x y events, LinkedReplay (linkedFamily true base) a s events x ∧
      LinkedReplay (linkedFamily true base) b t events y ∧
      ScalarResult s x (scalarValue s p) ∧ ScalarResult t y (scalarValue t q) ∧
      events.length = scalarCount true := by
  obtain ⟨x, y, events, runA, runB, resultA, resultB, count⟩ :=
    Crypto.BlsG1Mul.Standard.X86_64.ADX.scalar_serial_pair s t left right same p q ps pt
  exact ⟨x, y, events, lift_scalarADX runA, lift_scalarADX runB, resultA, resultB, count⟩

theorem scalar_setup_and_call (adx again : Bool) {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (scalarSetupOffset again)) (live : s.ms = none)
    (mapped : loaded (wrapperBytes adx) base s) (code : CodeAuthority (wrapperBytes adx) base a)
    (grants : DataGrants a (scalarArgs again) s)
    (stack : ∀ j < 8, let p := s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j
        canonical p = true ∧ a.writable p) :
    LinkedReplay (linkedFamily adx base) a s
      (Crypto.BlsG1Compress.X86_64.wrapperEvents (scalarArgs again) s ++
        [wrapperCallEvent adx (scalarSite again) (execute (scalarArgs again) s)])
      (scalarEntry adx again s) := by
  have args := scalar_arguments again adx base s live pc
  obtain ⟨events, setup, _, observed⟩ := wrapper_replay (checked_scalar_arguments adx again)
    pc mapped code (wrapper_data_of_grants grants) args.live
  have callPC : (execute (scalarArgs again) s).rip = base + BitVec.ofNat 64 (callOffset adx (scalarSite again)) := by
    rw [(scalar_sites adx again).1]
    exact args.pc
  have call := wrapper_call_replay adx (scalarSite again) callPC args.live
    (setup.keeps_code code mapped) code (by simpa only [args.stack] using stack)
  rw [observed] at setup
  exact lift_wrapper (setup.append call)

#print axioms standard_scalar_pair
#print axioms adx_scalar_pair
#print axioms scalar_setup_and_call

end Crypto.BlsG1InSubgroup.X86_64
